// 三麻搶牌心理戰：權威伺服器（牌山、手牌、判定都只在這裡）
const express=require('express'),http=require('http'),path=require('path'),crypto=require('crypto').webcrypto;
const GAME_CONFIG={stealFee:3000,blockFee:2000,startPoints:35000,countdown:4,turnSeconds:30,swapSeconds:15,refundStealOnBlock:false,aiDelay:700,matchWait:15};
const CFG=GAME_CONFIG,k=Math.floor;

function makeGame(seats,emit){
const me=-1,quick=false,tick=null;let S=null,claims=[],timer,left=0,done=-1,deadline=0;
const esc=String,render=()=>{},sound=n=>emit.sound(n),bot=i=>seats[i].ai||!seats[i].online;
const YAO=[0,8,9,17,18,26,27,28,29,30,31,32,33];
function face(x,attr){const t=k(x),red=x%1?' red':'';let a,b='',c='';
 if(t<9){a='一二三四五六七八九'[t];b='萬';c='m'}else if(t<18){a=t-8;b='筒'}else if(t<27){a=t-17;b='索';c='s'}else{a='東南西北白發中'[t-27];c=t==32?'s':t==33?'red':''}
 const g=attr?'button':'span';return `<${g} class="t ${c}${red}" ${attr||''}>${a}${b?`<small>${b}</small>`:''}</${g}>`}
function cnt(a){const c=Array(34).fill(0);a.forEach(x=>c[k(x)]++);return c}
function sets(c){let i=c.findIndex(n=>n);if(i<0)return[[]];let out=[];
 if(c[i]>=3){c[i]-=3;sets(c).forEach(r=>out.push([{t:i},...r]));c[i]+=3}
 if(i<27&&i%9<7&&c[i+1]&&c[i+2]){c[i]--;c[i+1]--;c[i+2]--;sets(c).forEach(r=>out.push([{t:i,q:1},...r]));c[i]++;c[i+1]++;c[i+2]++}
 return out}
function forms(c){let o=[];for(let p=0;p<34;p++)if(c[p]>1){c[p]-=2;sets(c).forEach(s=>o.push({p,s}));c[p]+=2}return o}
const seven=c=>c.filter(n=>n==2).length==7, orphan=c=>YAO.every(i=>c[i])&&YAO.reduce((a,i)=>a+c[i],0)==14;
function complete(c){return forms(c).length>0||seven(c)||orphan(c)}
function waits(h){const c=cnt(h),w=[];for(let t=0;t<34;t++){if((t>0&&t<8)||c[t]>3)continue;c[t]++;if(complete(c))w.push(t);c[t]--}return w}
function score(seat,win,tsumo){
 const P=S.pl[seat],h=tsumo?P.h:[...P.h,win],w=k(win),c=cnt(h),closed=!P.m.length;
 const all=[...h,...P.m.flatMap(t=>[t,t,t])],ac=cnt(all),used=ac.map((n,i)=>n?i:-1).filter(i=>i>=0);
 const seatW=27+(seat-S.kyoku%3+3)%3,roundW=27+k(S.kyoku/3);
 const suits=new Set(used.filter(t=>t<27&&t>8).map(t=>k(t/9))),man=used.some(t=>t<9),hon=used.some(t=>t>26);
 const base=[];
 if(P.riichi){base.push(['立直',1]);if(P.ippatsu)base.push(['一發',1])}
 if(tsumo&&closed)base.push(['門前自摸',1]);
 if(tsumo&&P.rin)base.push(['嶺上開花',1]);
 if(!S.wall.length)base.push([tsumo?'海底摸月':'河底撈魚',1]);
 if(used.every(t=>!YAO.includes(t)))base.push(['斷么九',1]);
 if(used.every(t=>YAO.includes(t))&&hon)base.push(['混老頭',2]);
 if(suits.size+(man?1:0)==1)base.push(hon?['混一色',closed?3:2]:['清一色',closed?6:5]);
 const ym=[];
 if(used.every(t=>t>26))ym.push('字一色');
 if(used.every(t=>YAO.includes(t)&&t<27))ym.push('清老頭');
 if(used.every(t=>[19,20,21,23,25,32].includes(t)))ym.push('綠一色');
 if(closed&&orphan(c))ym.push('國士無雙');
 let cand=[];
 if(closed&&seven(c))cand.push({y:[['七對子',2]],fu:25,ym:[]});
 for(const f of forms(c)){
  const spots=[];if(f.p==w)spots.push(-1);
  f.s.forEach((s,i)=>{if(s.q?w>=s.t&&w<=s.t+2:s.t==w)spots.push(i)});
  for(const at of spots){
   const M=[...f.s.map((s,i)=>({...s,o:!tsumo&&i==at&&!s.q})),...P.m.map(t=>({t:k(t),o:true}))];
   const q=M.filter(s=>s.q),tri=M.filter(s=>!s.q),ws=at<0?null:f.s[at];
   const two=!!(ws&&ws.q&&((w==ws.t&&ws.t%9<6)||(w==ws.t+2&&ws.t%9>0)));
   const yp=(f.p>30)+(f.p==seatW)+(f.p==roundW),y=[],m=[];
   const pinfu=closed&&q.length==4&&!yp&&two;
   let fu=20+(closed&&!tsumo?10:0)+(tsumo&&!pinfu?2:0)+2*yp+(at<0||(ws.q&&!two)?2:0);
   tri.forEach(s=>fu+=(s.o?2:4)*(YAO.includes(s.t)?2:1));
   fu=Math.ceil(fu/10)*10;if(!closed&&fu<30)fu=30;
   if(pinfu)y.push(['平和',1]);
   tri.forEach(s=>{if(s.t>30)y.push(['役牌 '+'白發中'[s.t-31],1]);if(s.t==seatW)y.push(['自風',1]);if(s.t==roundW)y.push(['場風',1])});
   const ids=q.map(s=>s.t),dup=Object.values(ids.reduce((o,t)=>(o[t]=(o[t]||0)+1,o),{})).reduce((a,n)=>a+k(n/2),0);
   if(closed&&dup==1)y.push(['一盃口',1]);if(closed&&dup==2)y.push(['二盃口',3]);
   if([9,18].some(b=>[0,3,6].every(d=>ids.includes(b+d))))y.push(['一氣通貫',closed?2:1]);
   if([1,2,3,4,5,6,7,8,9].some(n=>[n-1,n+8,n+17].every(t=>tri.some(s=>s.t==t))))y.push(['三色同刻',2]);
   const edge=s=>s.q?s.t%9==0||s.t%9==6:YAO.includes(s.t);
   if(q.length&&M.every(edge)&&YAO.includes(f.p))y.push(hon?['混全帶么九',closed?2:1]:['純全帶么九',closed?3:2]);
   if(tri.length==4)y.push(['對對和',2]);
   const an=tri.filter(s=>!s.o).length;if(an==3)y.push(['三暗刻',2]);if(an==4)m.push('四暗刻');
   const dr=tri.filter(s=>s.t>30).length,wd=tri.filter(s=>s.t>26&&s.t<31).length;
   if(dr==3)m.push('大三元');else if(dr==2&&f.p>30)y.push(['小三元',2]);
   if(wd==4)m.push('大四喜');else if(wd==3&&f.p>26&&f.p<31)m.push('小四喜');
   cand.push({y,fu:pinfu&&tsumo?20:fu,ym:m});
  }
 }
 if(!cand.length&&ym.length)cand=[{y:[],fu:30,ym:[]}];
 let best=null;
 const next=t=>t==0?8:t==8?0:t<27?k(t/9)*9+(t+1)%9:t<31?27+(t-26)%4:31+(t-30)%3;
 for(const x of cand){
  const yk=[...ym,...x.ym];let y=[...base,...x.y],han=y.reduce((a,v)=>a+v[1],0),b,names;
  if(yk.length){b=8000*yk.length;names=yk.join('、')}
  else{if(!han)continue;
   const tiles=[...all,...P.n];
   const dora=ind=>tiles.filter(t=>k(t)==next(k(ind))).length;
   const extra=[['寶牌',dora(S.ind)],['裏寶牌',P.riichi?dora(S.ura):0],['赤寶牌',tiles.filter(t=>t%1).length],['拔北',P.n.length]].filter(v=>v[1]);
   y=[...y,...extra];han=y.reduce((a,v)=>a+v[1],0);
   b=han>=13?8000:han>=11?6000:han>=8?4000:han>=6?3000:han>=5?2000:Math.min(2000,x.fu*2**(han+2));
   names=y.map(v=>v[0]+' '+v[1]).join('、')+`（${han}翻${x.fu}符）`}
  if(!best||b>best.b)best={b,names}}
 return best}
const up=n=>Math.ceil(n/100)*100;
function deal(o){
 const w=[];for(let t=0;t<34;t++)if(t==0||t>7)for(let i=0;i<4;i++)w.push(i==0&&(t==13||t==22)?t+.5:t);
 for(let i=w.length-1;i;i--){const r=crypto.getRandomValues(new Uint32Array(1))[0]%(i+1);[w[i],w[r]]=[w[r],w[i]]}
 const dead=w.splice(0,14);
 const pl=[0,1,2].map(()=>({h:w.splice(0,13).sort((a,b)=>a-b),m:[],n:[],r:[],seen:[],riichi:false,ippatsu:false,temp:false,rin:false}));
 const s={...o,wall:w,ind:dead[0],ura:dead[1],pl,msg:'',phase:'act',turn:o.kyoku%3};
 s.drawn=w.pop();pl[s.turn].h.push(s.drawn);return s}
function draw(seat){
 if(!S.wall.length){const ten=S.pl.map(p=>waits(p.h).length>0),n=ten.filter(x=>x).length;
  if(n&&n<3)ten.forEach((t,i)=>S.pts[i]+=t?2000/n:-2000/(3-n));
  S.phase='end';S.msg='流局。聽牌：'+(ten.map((t,i)=>t?S.names[i]:'').filter(x=>x).join('、')||'無人');
  S.keep=ten[S.kyoku%3];S.draw=true;return}
 S.turn=seat;S.phase='act';S.drawn=S.wall.pop();S.pl[seat].h.push(S.drawn);S.pl[seat].temp=false}
function winGame(seat,from,res){
 const dealer=S.kyoku%3,tsumo=from==null;let got=0;
 for(let i=0;i<3;i++){if(i==seat||(!tsumo&&i!=from))continue;
  const pay=tsumo?up(res.b*(seat==dealer||i==dealer?2:1))+100*S.honba:up(res.b*(seat==dealer?6:4))+200*S.honba;
  S.pts[i]-=pay;got+=pay}
 got+=S.pot;S.pts[seat]+=got+1000*S.sticks;S.sticks=0;S.pot=0;S.wins[seat]++;S.phase='end';S.draw=false;S.keep=seat==dealer;S.winner=seat;
 S.msg=`${S.names[seat]} ${tsumo?'自摸':'榮和'}，得 ${got} 點：${res.names}`}

// ===== 向聽數與 AI =====
function sh(c,open){let best=8;(function f(i,m,t,p){while(i<34&&!c[i])i++;if(i>33){best=Math.min(best,8-2*m-Math.min(t,4-m)-p);return}
 const run=i<27&&i%9<7,use=(a,dm,dt,dp)=>{if(a.some(x=>!c[x]))return;a.forEach(x=>c[x]--);if(a.every(x=>c[x]>=0))f(i,m+dm,t+dt,p+dp);a.forEach(x=>c[x]++)};
 if(c[i]>2)use([i,i,i],1,0,0);if(run)use([i,i+1,i+2],1,0,0);if(c[i]>1){if(!p)use([i,i],0,0,1);use([i,i],0,1,0)}
 if(m+t<4&&i<27){if(i%9<8)use([i,i+1],0,1,0);if(run)use([i,i+2],0,1,0)}
 const n=c[i];c[i]=0;f(i+1,m,t,p);c[i]=n})(0,open,0,0);
 if(!open)best=Math.min(best,6-c.filter(n=>n>1).length+Math.max(0,7-c.filter(n=>n).length));return best}
function worst(i){const p=S.pl[i];let out=0,bs=1e9;p.h.forEach((t,j)=>{const c=cnt(p.h.filter((_,x)=>x!=j)),x=k(t);
 let near=c[x]*3;if(x<27)for(const d of[-2,-1,1,2])if(k((x+d)/9)==k(x/9)&&x+d>=0)near+=c[x+d]*(3-Math.abs(d));
 const v=sh(c,p.m.length)*100+near+(t%1?5:0);if(v<bs){bs=v;out=j}});return out}
const dora=()=>{const t=k(S.ind);return t==0?8:t==8?0:t<27?k(t/9)*9+(t+1)%9:t<31?27+(t-26)%4:31+(t-30)%3};
function aiWants(i){const p=S.pl[i],t=S.last.t,now=sh(cnt(p.h),p.m.length);
 if(canRon(i))return'ron';
 if(canPon(i)&&(k(t)>30||k(t)==27))return'pon';
 if(canSteal(i)){const h=[...p.h,t];const gain=sh(cnt(h),p.m.length)<now,d=k(t)==dora()||t%1;
  if(Math.random()<(gain&&now<3?.3:0)+(d?.25:0))return'steal'}
 return'pass'}
function aiAct(){const i=S.turn,p=S.pl[i];
 if(S.drawn!=null){if(complete(cnt(p.h))&&score(i,S.drawn,true))return handle(i,'tsumo');
  if(p.h.includes(30)&&S.wall.length&&!p.riichi)return handle(i,'nuki')}
 const j=p.riichi?p.h.indexOf(S.drawn):worst(i);
 handle(i,'cut',{i:j,r:!p.riichi&&!p.m.length&&S.pts[i]>=1000&&S.wall.length>3&&waits(p.h.filter((_,x)=>x!=j)).length>0})}
const canRon=i=>{const p=S.pl[i],w=waits(p.h);return w.includes(k(S.last.t))&&!p.temp&&!w.some(x=>p.seen.includes(x))&&!!score(i,S.last.t,false)};
const canPon=i=>!S.pl[i].riichi&&S.wall.length>0&&cnt(S.pl[i].h)[k(S.last.t)]>1;
const canSteal=i=>!S.pl[i].riichi&&S.pts[i]>=CFG.stealFee&&S.wall.length>0;
const eligible=()=>[0,1,2].filter(i=>i!=S.last.by&&(canRon(i)||canPon(i)||canSteal(i)));
function after(){draw((S.last.by+1)%3);sound('draw');sync()}
function riichiPay(){const L=S.pl[S.last.by];if(L.pending){L.pending=false;S.pts[S.last.by]-=1000;S.sticks++}}
function resolve(){const by=S.last.by,el=eligible();if(!el.every(i=>claims[i]))return;
 el.forEach(i=>{if(canRon(i)&&claims[i]!='ron')S.pl[i].temp=true});
 const order=[(by+1)%3,(by+2)%3],find=c=>order.find(i=>el.includes(i)&&claims[i]==c),ron=find('ron'),pon=find('pon'),st=find('steal');
 if(ron!=null){sound('win');winGame(ron,by,score(ron,S.last.t,false));return sync()}
 riichiPay();
 if(pon!=null){const p=S.pl[pon],t=k(S.last.t),g=[];p.h=p.h.filter(x=>k(x)==t&&g.length<2?(g.push(x),false):true);
  p.m.push(g.some(x=>x%1)||S.last.t%1?t+.5:t);S.pl[by].r.pop();S.pl.forEach(q=>q.ippatsu=false);S.turn=pon;S.phase='act';S.drawn=null;return sync()}
 if(st!=null&&canSteal(st)){sound('steal');S.pts[st]-=CFG.stealFee;S.pot+=CFG.stealFee;S.steal=st;S.phase='block';S.msg=`${S.names[st]} 發動搶牌！`;
  if(S.pts[by]<CFG.blockFee)return block(false);return sync()}
 after()}
function block(yes){const st=S.steal,by=S.last.by;
 if(yes){sound('block');S.pts[by]-=CFG.blockFee;S.pot+=CFG.blockFee;S.blocks[by]++;if(CFG.refundStealOnBlock){S.pts[st]+=CFG.stealFee;S.pot-=CFG.stealFee}
  S.msg=`${S.names[by]} 護牌成功，擋下 ${S.names[st]}`;return after()}
 S.phase='swap';S.msg=`${S.names[st]} 搶到了！選一張牌交換`;sync()}
function handle(i,a,v){if(!S)return;const p=S.pl[i];
 if(a=='claim'&&S.phase=='claim'){claims[i]=v;if(i==me){done=S.step;clearInterval(tick);left=0}resolve();if(S.phase=='claim')render()}
 else if(a=='block'&&S.phase=='block'&&i==S.last.by)block(v&&S.pts[i]>=CFG.blockFee);
 else if(a=='swap'&&S.phase=='swap'&&i==S.steal){const L=S.pl[S.last.by],give=p.h[v];p.h[v]=S.last.t;p.h.sort((a,b)=>a-b);L.r[L.r.length-1]=give;L.seen.push(k(give));S.pl.forEach(q=>q.ippatsu=false);S.steals[i]++;S.msg=`${S.names[i]} 搶牌換牌完成`;after()}
 else if(a=='next'&&S.phase=='end'){const ky=S.kyoku+(S.keep?0:1);
  if(quick||ky>2||S.pts.some(x=>x<0))S.phase='over';else{S=deal({...S,kyoku:ky,honba:S.keep||S.draw?S.honba+1:0});sound('draw')}
  sync()}
 else if(S.phase=='act'&&S.turn==i){
  if(a=='tsumo'&&S.drawn!=null){const r=complete(cnt(p.h))&&score(i,S.drawn,true);if(r){sound('win');winGame(i,null,r);sync()}}
  if(a=='nuki'&&S.drawn!=null&&S.wall.length&&p.h.includes(30)){p.h.splice(p.h.indexOf(30),1);p.n.push(30);p.h.sort((a,b)=>a-b);S.pl.forEach(q=>q.ippatsu=false);draw(i);p.rin=true;sync()}
  if(a=='cut'){const t=p.h[v.i];if(t==null||(p.riichi&&t!==S.drawn))return;
   if(v.r&&!p.riichi){if(p.m.length||S.pts[i]<1000||!waits(p.h.filter((_,j)=>j!=v.i)).length)return;p.riichi=p.ippatsu=p.pending=true}else p.ippatsu=false;
   p.h.splice(v.i,1);p.h.sort((a,b)=>a-b);p.r.push(t);p.seen.push(k(t));p.rin=false;S.msg='';sound('cut');
   S.pl.forEach((q,j)=>{if(j!=i&&q.riichi&&waits(q.h).includes(k(t))&&!score(j,t,false))q.temp=true});
   S.last={t,by:i};S.drawn=null;claims=[];if(eligible().length){S.phase='claim';sync()}else{riichiPay();after()}}}}

function sync(){S.step++;clearTimeout(timer);deadline=0;const st=S.step;
 const later=(f,ms)=>timer=setTimeout(()=>{if(S.step==st)f()},ms),wait=(f,sec)=>{deadline=Date.now()+sec*1000;later(f,sec*1000)};
 if(S.phase=='act'){const i=S.turn;if(bot(i))later(aiAct,CFG.aiDelay);else wait(()=>{const p=S.pl[i],j=S.drawn!=null?p.h.indexOf(S.drawn):worst(i);handle(i,'cut',{i:j})},CFG.turnSeconds)}
 if(S.phase=='claim'){const el=eligible(),humans=el.filter(i=>!bot(i));
  const finish=()=>{el.forEach(i=>claims[i]||(claims[i]=bot(i)?aiWants(i):'pass'));resolve()};
  if(humans.length){wait(finish,CFG.countdown);const t=setTimeout(()=>{if(S.step!=st)return;el.filter(bot).forEach(i=>claims[i]=aiWants(i));resolve()},CFG.aiDelay)}else later(finish,CFG.aiDelay)}
 if(S.phase=='block'){const i=S.last.by;if(!bot(i))wait(()=>block(false),CFG.countdown);else later(()=>handle(i,'block',S.pts[i]>=CFG.blockFee&&Math.random()<(k(S.last.t)==dora()?.6:.15)),CFG.aiDelay)}
 if(S.phase=='swap'){const i=S.steal,auto=()=>handle(i,'swap',worst(i));if(bot(i))later(auto,CFG.aiDelay);else wait(auto,CFG.swapSeconds)}
 emit.state()}
function view(i){const end=S.phase=='end'||S.phase=='over',p=S.pl[i],my=S.phase=='act'&&S.turn==i,
  claim=S.phase=='claim'&&!claims[i]&&eligible().includes(i);
 const can={ron:claim&&canRon(i),pon:claim&&canPon(i),steal:claim&&canSteal(i),block:S.phase=='block'&&S.last.by==i,swap:S.phase=='swap'&&S.steal==i,
  tsumo:my&&S.drawn!=null&&complete(cnt(p.h))&&!!score(i,S.drawn,true),nuki:my&&S.drawn!=null&&p.h.includes(30)&&S.wall.length>0&&(!p.riichi||S.drawn==30),
  riichi:my&&S.drawn!=null&&!p.riichi&&!p.m.length&&S.wall.length>3&&S.pts[i]>=1000&&p.h.some((_,j)=>waits(p.h.filter((_,x)=>x!=j)).length>0)};
 return{me:i,can,left:deadline?Math.max(0,Math.ceil((deadline-Date.now())/1000)):0,
  S:{kyoku:S.kyoku,honba:S.honba,phase:S.phase,turn:S.turn,msg:S.msg,pot:S.pot,ind:S.ind,ura:end?S.ura:null,wall:S.wall.length,pts:S.pts,names:S.names,last:S.last,
   wins:S.wins,steals:S.steals,blocks:S.blocks,drawn:my?S.drawn:null,
   pl:S.pl.map((q,j)=>({r:q.r,m:q.m,n:q.n,riichi:q.riichi,len:q.h.length,h:j==i||end?q.h:null}))}}}
return{
 start(){S=deal({kyoku:0,honba:0,sticks:0,pot:0,wins:[0,0,0],steals:[0,0,0],blocks:[0,0,0],pts:Array(3).fill(CFG.startPoints),names:seats.map(s=>s.name),step:0});sync()},
 view,over:()=>S.phase=='over',stop:()=>clearTimeout(timer),
 act(i,a,v){const p=S.pl[i],idx=x=>Number.isInteger(x)&&x>=0&&x<p.h.length;
  if(a=='claim'){if(S.phase!='claim'||claims[i]||!eligible().includes(i))return;
   if(!['pass','ron','pon','steal'].includes(v)||(v=='steal'&&!canSteal(i))||(v=='ron'&&!canRon(i))||(v=='pon'&&!canPon(i)))return'現在不能這樣做（點數不足或條件不符）'}
  if(a=='block'&&v&&S.pts[i]<CFG.blockFee)return'點數不足，無法護牌';
  if(a=='swap'&&!idx(v))return;if(a=='cut'&&!(v&&idx(v.i)))return;
  if(!['claim','block','swap','cut','tsumo','nuki','next'].includes(a))return;
  handle(i,a,v);if(a=='claim'&&S.phase=='claim')emit.state()}}}

// ===== 房間與連線 =====
const app=express();app.get('/',(q,r)=>r.sendFile(path.join(__dirname,'index.html')));
const server=http.createServer(app),io=new(require('socket.io').Server)(server);
const rooms=new Map();
const code=()=>{let c;do{c=Array.from(crypto.getRandomValues(new Uint8Array(6)),b=>'ABCDEFGHJKLMNPQRSTUVWXYZ23456789'[b%32]).join('')}while(rooms.has(c));return c};
function lobby(r){r.seats.forEach((s,i)=>s&&!s.ai&&s.online&&io.to(s.sid).emit('lobby',{code:r.code,random:r.random,you:i,host:r.host==s.token,wait:CFG.matchWait,started:!!r.game,
  seats:r.seats.map(x=>x&&{name:x.name,ai:x.ai,online:x.online})}))}
const each=(r,f)=>r.seats.forEach((s,i)=>s&&!s.ai&&s.online&&f(s,i));
function begin(r){if(r.game||r.seats.some(s=>!s))return lobby(r);
 r.game=makeGame(r.seats,{state:()=>each(r,(s,i)=>io.to(s.sid).emit('state',r.game.view(i))),sound:n=>each(r,s=>io.to(s.sid).emit('sound',n))});
 lobby(r);r.game.start()}
const bot=i=>({ai:true,online:true,name:['AI 阿龍','AI 小雀','AI 老莊'][i]});
io.on('connection',sock=>{let room,token;
 const seat=()=>room?room.seats.findIndex(s=>s&&s.token==token):-1;
 function leave(){const i=seat();if(i<0)return;const r=room;if(r.game)r.seats[i]={...r.seats[i],ai:true,online:true,token:null,name:r.seats[i].name};else r.seats[i]=null;
  if(r.host==token)r.host=r.seats.find(s=>s&&!s.ai)?.token;room=null;lobby(r)}
 sock.on('enter',d=>{if(!d||typeof d.token!='string'||d.token.length<8)return;token=d.token;
  const name=String(d.name||'').replace(/[<>&"']/g,'').slice(0,8)||'玩家',has=r=>r.seats.some(s=>s&&s.token==token);
  let r;
  if(d.mode=='create'){leave();r={code:code(),seats:[null,null,null],host:token};rooms.set(r.code,r)}
  else if(d.mode=='match'){leave();r=[...rooms.values()].find(x=>x.random&&!x.game&&x.seats.includes(null)&&x.seats.some(s=>s&&s.online&&!s.ai));
   if(!r){r={code:code(),random:true,seats:[null,null,null],host:token};rooms.set(r.code,r)}}
  else r=rooms.get(String(d.code||'').toUpperCase());
  if(!r)return sock.emit('err','找不到這個房間',true);
  let i=r.seats.findIndex(s=>s&&s.token==token);
  if(i<0){i=r.seats.indexOf(null);if(i<0||r.game)return sock.emit('err','房間已滿或已開局',true);r.seats[i]={token,name}}
  Object.assign(r.seats[i],{sid:sock.id,online:true,ai:false});room=r;lobby(r);
  if(r.game)sock.emit('state',r.game.view(i));else if(r.random&&r.seats.every(s=>s))begin(r)});
 sock.on('room',d=>{const r=room,i=seat();if(i<0||r.game||!d)return;const host=r.host==token,j=d.seat;
  if(d.cmd=='fill'&&(host||r.random)){r.seats=r.seats.map((s,x)=>s||bot(x));return begin(r)}
  if(!host)return;
  if(d.cmd=='start')return begin(r);
  if([0,1,2].includes(j)&&j!=i){const s=r.seats[j];if(d.cmd=='ai')r.seats[j]=s?.ai?null:s||bot(j);
   if(d.cmd=='kick'&&s&&!s.ai){io.to(s.sid).emit('err','你已被房主移出房間',true);r.seats[j]=null}lobby(r)}});
 sock.on('act',d=>{const i=seat();if(i<0||!room.game||!d)return;const m=room.game.act(i,d.a,d.v);if(m)sock.emit('err',m)});
 sock.on('leave',leave);
 sock.on('disconnect',()=>{const i=seat();if(i<0||room.seats[i].sid!=sock.id)return;room.seats[i].online=false;lobby(room)})});
setInterval(()=>rooms.forEach((r,c)=>{if(r.seats.some(s=>s&&!s.ai&&s.online))r.idle=0;else if(++r.idle>10){r.game?.stop();rooms.delete(c)}else r.idle=r.idle||1}),60000);
server.listen(process.env.PORT||3000,()=>console.log('開好了： http://localhost:'+(process.env.PORT||3000)));
