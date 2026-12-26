/* Strong Plan 3D: a small WebGL2 engine that poses a sculpted athlete, muscle by muscle, with equipment.
   G3.load(url) -> body data. G3.view(canvas, opts) -> live view. G3.shot(recipe, opts) -> one frame. */
var G3=(function(){
"use strict";
var R=Math.PI/180;
/* ---------- vectors and 3x4 matrices (row major, 12 numbers) ---------- */
function v(x,y,z){return [x,y,z]}
function add(a,b){return [a[0]+b[0],a[1]+b[1],a[2]+b[2]]}
function sub(a,b){return [a[0]-b[0],a[1]-b[1],a[2]-b[2]]}
function mul(a,s){return [a[0]*s,a[1]*s,a[2]*s]}
function mad(a,b,s){return [a[0]+b[0]*s,a[1]+b[1]*s,a[2]+b[2]*s]}
function dot(a,b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]}
function crs(a,b){return [a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]]}
function len(a){return Math.sqrt(dot(a,a))}
function nrm(a){var l=len(a)||1e-9;return [a[0]/l,a[1]/l,a[2]/l]}
function perp(a,d){return mad(a,d,-dot(a,d))}
function lerp(a,b,t){return [a[0]+(b[0]-a[0])*t,a[1]+(b[1]-a[1])*t,a[2]+(b[2]-a[2])*t]}
function cl(x,a,b){return x<a?a:x>b?b:x}
var I=[1,0,0,0,0,1,0,0,0,0,1,0];
function mm(a,b){var o=new Array(12);for(var r=0;r<3;r++)for(var c=0;c<4;c++)o[r*4+c]=a[r*4]*b[c]+a[r*4+1]*b[4+c]+a[r*4+2]*b[8+c]+(c===3?a[r*4+3]:0);return o}
function mp(m,p){return [m[0]*p[0]+m[1]*p[1]+m[2]*p[2]+m[3],m[4]*p[0]+m[5]*p[1]+m[6]*p[2]+m[7],m[8]*p[0]+m[9]*p[1]+m[10]*p[2]+m[11]]}
function md(m,p){return [m[0]*p[0]+m[1]*p[1]+m[2]*p[2],m[4]*p[0]+m[5]*p[1]+m[6]*p[2],m[8]*p[0]+m[9]*p[1]+m[10]*p[2]]}
function mdT(m,p){return [m[0]*p[0]+m[4]*p[1]+m[8]*p[2],m[1]*p[0]+m[5]*p[1]+m[9]*p[2],m[2]*p[0]+m[6]*p[1]+m[10]*p[2]]}
function rx(a){var c=Math.cos(a*R),s=Math.sin(a*R);return [1,0,0,0,0,c,-s,0,0,s,c,0]}
function ry(a){var c=Math.cos(a*R),s=Math.sin(a*R);return [c,0,s,0,0,1,0,0,-s,0,c,0]}
function rz(a){var c=Math.cos(a*R),s=Math.sin(a*R);return [c,-s,0,0,s,c,0,0,0,0,1,0]}
function frame(a,b,c,p){return [a[0],b[0],c[0],p?p[0]:0,a[1],b[1],c[1],p?p[1]:0,a[2],b[2],c[2],p?p[2]:0]}
/* rotation taking orthonormal frame (a0,b0,c0) to (a1,b1,c1) */
function f2f(a0,b0,c0,a1,b1,c1){var o=new Array(12);for(var r=0;r<3;r++){for(var c=0;c<3;c++)o[r*4+c]=a1[r]*a0[c]+b1[r]*b0[c]+c1[r]*c0[c];o[r*4+3]=0}return o}
/* rotation m about point: rest joint j0 goes to j1 */
function at(m,j0,j1){var q=md(m,j0);return [m[0],m[1],m[2],j1[0]-q[0],m[4],m[5],m[6],j1[1]-q[1],m[8],m[9],m[10],j1[2]-q[2]]}
function tr(x,y,z){return [1,0,0,x,0,1,0,y,0,0,1,z]}
function sc(x,y,z){return [x,0,0,0,0,y,0,0,0,0,z,0]}
/* matrix for a unit cylinder (0..1 along y, radius 1) between two points */
function stick(a,b,r,r2){var d=sub(b,a),l=len(d)||1e-6,y=mul(d,1/l),x=nrm(Math.abs(y[1])<.95?crs(y,[0,1,0]):crs(y,[1,0,0])),z=crs(x,y);return [x[0]*r,d[0],z[0]*(r2||r),a[0],x[1]*r,d[1],z[1]*(r2||r),a[1],x[2]*r,d[2],z[2]*(r2||r),a[2]]}
/* frame at p with axis x along a and up hint u */
function axisM(p,a,u){var x=nrm(a),z=crs(x,u||[0,1,0]);if(len(z)<1e-3)z=crs(x,[0,0,1]);z=nrm(z);var y=crs(z,x);return [x[0],y[0],z[0],p[0],x[1],y[1],z[1],p[1],x[2],y[2],z[2],p[2]]}

/* ---------- body data ---------- */
var B=null,BM=null,gl=null,cv=null,PR={},tex=null,texData=null,MESH={},ready=false,failed=false,waiters=[];
function dec(s,T){var b=atob(s),n=b.length,u=new Uint8Array(n);for(var i=0;i<n;i++)u[i]=b.charCodeAt(i);return new T(u.buffer)}
function setup(d){B=d;var n=d.n,pos=dec(d.pos,Int16Array),nr=dec(d.nrm,Uint8Array),bi=dec(d.bi,Uint8Array),bw=dec(d.bw,Uint8Array),lb=dec(d.lab,Uint8Array),bd=dec(d.bd,Uint8Array),tri=dec(d.tri,Uint16Array),fb=dec(d.fib,Int16Array),mir=d.mir;
 var nb=0,mp2=new Int32Array(n);for(var i=0;i<n;i++)mp2[i]=bd[i]?i:n+nb++;var N=n+nb,S=44,buf=new ArrayBuffer(N*S),f=new Float32Array(buf),u8=new Uint8Array(buf),i8=new Int8Array(buf),i16=new Int16Array(buf);
 for(var i=0;i<n;i++)for(var k=0;k<2;k++){if(k&&bd[i])continue;var o=(k?mp2[i]:i),b=o*S;f[o*11]=pos[i*4]/16000*(k?-1:1);f[o*11+1]=pos[i*4+1]/16000;f[o*11+2]=pos[i*4+2]/16000;
  i8[b+12]=(nr[i*4]<<24>>24)*(k?-1:1);u8[b+13]=nr[i*4+1];u8[b+14]=nr[i*4+2];i8[b+15]=Math.round(pos[i*4+3]/32767*127);
  for(var q=0;q<8;q++){var id=bi[i*8+q];u8[b+16+q]=k?mir[id]:id;u8[b+24+q]=bw[i*8+q]}
  for(q=0;q<8;q++)u8[b+32+q]=lb[i*8+q];i16[o*22+20]=fb[i*2];u8[b+42]=Math.round(fb[i*2+1]/32767*255);u8[b+43]=nr[i*4+3]}
 var nt=tri.length,T=new Uint16Array(nt*2);T.set(tri);for(var i=0;i<nt;i+=3){T[nt+i]=mp2[tri[i]];T[nt+i+1]=mp2[tri[i+2]];T[nt+i+2]=mp2[tri[i+1]]}
 BM={buf:buf,tri:T,n:N,nt:T.length,f:f,u:u8,i8:i8};
 B.foc=B.labels.map(function(l,L){if(!L)return null;var c=[0,0,0],k=0,o,q,b,W=function(o){b=o*S;for(q=0;q<4;q++)if(u8[b+32+q]===L)return u8[b+36+q];return 0},best=-1,bd2=1e9;for(o=0;o<n;o++)if(W(o)>205){c=add(c,[f[o*11],f[o*11+1],f[o*11+2]]);k++}if(!k)return null;c=mul(c,1/k);for(o=0;o<n;o++)if(W(o)>205){var d2=[f[o*11]-c[0],f[o*11+1]-c[1],f[o*11+2]-c[2]],e=dot(d2,d2);if(e<bd2){bd2=e;best=o}}return {L:best,R:mp2[best]}});
 B.hand={};for(var h in d.hands){var H=d.hands[h];B.hand[h]={p:dec(H.p,Int16Array),q:dec(H.q,Uint8Array),t:dec(H.t,Uint16Array)}}
 /* the top of the upper arm twists less than the elbow: shoulder muscles follow a second, calmer bone */
 ["L","R"].forEach(function(z){var ia=B.bones.indexOf("arm"+z),it=B.bones.length;B.bones.push("armT"+z);var J0=B.J["arm"+z];B.prims.forEach(function(p){[["aa","a"],["ab","b"]].forEach(function(k){var o=[];p[k[0]].forEach(function(e){if(e[0]!==ia){o.push(e);return}var q=cl((len(sub(p[k[1]],J0))-.06)/.20,0,1);q=q*q*(3-2*q);if(q>.01)o.push([ia,e[1]*q]);if(q<.99)o.push([it,e[1]*(1-q)])});p[k[0]]=o})})});
 /* rest frames per primitive */
 B.prims.forEach(function(p){p.dir=nrm(sub(p.b,p.a));p.L=len(sub(p.b,p.a));p.str=p.t===0||(p.t===2&&JSON.stringify(p.aa)!==JSON.stringify(p.ab));var nn=p.n||(Math.abs(p.dir[2])<.9?[0,0,1]:[1,0,0]);nn=nrm(perp(nn,p.dir));p.n0=nn;p.s0=crs(p.dir,nn)});
 var s=Math.SQRT1_2;B.arm0={L:{d:[s,-s,0],h:[-s,-s,0]},R:{d:[-s,-s,0],h:[-s,s,0]}}}

/* ---------- geometry for equipment ---------- */
function Geo(){this.v=[];this.i=[]}
Geo.prototype={
 put:function(P,N,T,col,M){var o=this.v.length/9,c=col||[.5,.55,.53,0];for(var k=0;k<P.length;k++){var p=M?mp(M,P[k]):P[k],n=N[k];if(M){var a=[M[0],M[4],M[8]],b=[M[1],M[5],M[9]],e=[M[2],M[6],M[10]];n=nrm(add(add(mul(a,n[0]/dot(a,a)),mul(b,n[1]/dot(b,b))),mul(e,n[2]/dot(e,e))))}this.v.push(p[0],p[1],p[2],n[0],n[1],n[2],c[0],c[1],c[2])}for(k=0;k<T.length;k++)this.i.push(o+T[k]);return this},
 /* rounded box */
 box:function(w,h,d,r,col,M){r=Math.min(r==null?.012:r,w/2-.0005,h/2-.0005,d/2-.0005);var P=[],N=[],T=[],hs=[w/2,h/2,d/2],K=[-1,-.72,-.3,.3,.72,1];
  var faces=[[0,1,2,1],[0,1,2,-1],[1,2,0,1],[1,2,0,-1],[2,0,1,1],[2,0,1,-1]];
  faces.forEach(function(F){var o=P.length;for(var a=0;a<6;a++)for(var b=0;b<6;b++){var q=[0,0,0],n=[0,0,0],g=[K[a],K[b]];q[F[2]]=F[3]*(hs[F[2]]-r);n[F[2]]=F[3];
    [[F[0],a],[F[1],b]].forEach(function(z){var ax=z[0],t=K[z[1]],inn=hs[ax]-r;if(z[1]===0||z[1]===5){q[ax]=(t<0?-1:1)*inn;n[ax]=t<0?-1:1}else if(z[1]===1||z[1]===4){q[ax]=(t<0?-1:1)*inn;n[ax]=(t<0?-1:1)*.414}else q[ax]=(z[1]===2?-1:1)*inn});
    n=nrm(n);P.push(mad(q,n,r));N.push(n)}
   for(a=0;a<5;a++)for(b=0;b<5;b++){var i0=o+a*6+b,i1=i0+1,i2=i0+6,i3=i0+7;if(F[3]>0)T.push(i0,i2,i1,i1,i2,i3);else T.push(i0,i1,i2,i1,i3,i2)}});
  this.put(P,N,T,col,M);
  /* the small things that make it read as a real machine: seams on pads, rubber caps on tubes, peg holes in uprights */
  if(!this.plain){this.plain=1;var D=[w,h,d],mn=D.indexOf(Math.min(w,h,d)),mx=D.indexOf(Math.max(w,h,d)),md2=3-mn-mx,E,t0=M||I,q=function(x,y,z){return mm(t0,tr(x,y,z))};
   if(col===C.pad&&D[mn]>.035&&D[md2]>.10){var ax=[0,1,2].filter(function(k){return k!==mn}),pp2=[],a2=D[ax[0]]/2,b2=D[ax[1]]/2;for(var k2=0;k2<4;k2++)for(var k3=0;k3<4;k3++){var an=(k2+k3/3)*Math.PI/2,v3=[0,0,0];v3[ax[0]]=(k2===0||k2===3?1:-1)*(a2-r)+Math.cos(an)*r;v3[ax[1]]=(k2<2?1:-1)*(b2-r)+Math.sin(an)*r;pp2.push(mp(t0,v3))}pp2.push(pp2[0]);for(k2=0;k2<16;k2++)this.lathe([[0,.0034],[len(sub(pp2[k2+1],pp2[k2])),.0034]],6,C.seam,axisM(pp2[k2],sub(pp2[k2+1],pp2[k2])))}
   else if(col===C.frame&&mx!==mn&&D[mx]>.34&&D[md2]<.105&&D[mn]>.032){E=[w+.005,h+.005,d+.005];E[mx]=.022;var o=[0,0,0];for(var s2=-1;s2<=1;s2+=2){o[mx]=s2*(D[mx]/2-.009);this.box(E[0],E[1],E[2],.006,C.rub,q(o[0],o[1],o[2]))}
    if(mx===1&&h>1.15&&M&&M[5]>.98&&w>.045&&d>.045){var hz=d/2+.0006;for(var hy=-h/2+.34;hy<h/2-.10;hy+=.085)this.lathe([[-hz,0],[-hz,.0095],[hz,.0095],[hz,0]],10,C.hole,mm(t0,[0,0,1,0,0,1,0,hy,-1,0,0,0]))}}
   this.plain=0}
  return this},
 /* lathe around x axis: profile [[x,r],...] */
 lathe:function(prof,seg,col,M){var P=[],N=[],T=[],n=prof.length;seg=seg||28;
  for(var k=0;k<n-1;k++){var a=prof[k],b=prof[k+1],dx=b[0]-a[0],dr=b[1]-a[1],l=Math.hypot(dx,dr)||1e-9,nx=-dr/l,nr=dx/l,o=P.length;
   for(var s=0;s<=seg;s++){var t=s/seg*2*Math.PI,c=Math.cos(t),q=Math.sin(t);P.push([a[0],a[1]*c,a[1]*q],[b[0],b[1]*c,b[1]*q]);N.push([nx,nr*c,nr*q],[nx,nr*c,nr*q])}
   for(s=0;s<seg;s++){var i=o+s*2;T.push(i,i+2,i+1,i+1,i+2,i+3)}}
  return this.put(P,N,T,col,M)},
 cyl:function(a,b,r,col,seg){var l=len(sub(b,a)),c=Math.min(.004,r*.3);return this.lathe([[0,0],[0,r-c],[c,r],[l-c,r],[l,r-c],[l,0]],seg||16,col,axisM(a,sub(b,a)))},
 tube:function(pts,r,col,seg){for(var i=0;i<pts.length-1;i++)this.cyl(pts[i],pts[i+1],r,col,seg||12);for(i=1;i<pts.length-1;i++)this.ball(pts[i],r*1.0,col,8);return this},
 ball:function(c,r,col,seg,sy){var P=[],N=[],T=[];seg=seg||16;var rn=Math.max(6,seg/2|0);for(var i=0;i<=rn;i++)for(var j=0;j<=seg;j++){var a=i/rn*Math.PI,b=j/seg*2*Math.PI,n=[Math.sin(a)*Math.cos(b),Math.cos(a),Math.sin(a)*Math.sin(b)];N.push(n);P.push([c[0]+n[0]*r,c[1]+n[1]*r*(sy||1),c[2]+n[2]*r])}
  for(i=0;i<rn;i++)for(j=0;j<seg;j++){var q=i*(seg+1)+j;T.push(q,q+1,q+seg+1,q+1,q+seg+2,q+seg+1)}return this.put(P,N,T,col)},
 torus:function(c,R0,r,ax,col,a0,a1,seg){var P=[],N=[],T=[],M=axisM(c,ax);seg=seg||24;a0=a0==null?0:a0;a1=a1==null?360:a1;for(var i=0;i<=seg;i++)for(var j=0;j<=10;j++){var a=(a0+(a1-a0)*i/seg)*R,b=j/10*2*Math.PI,n=[Math.sin(b),Math.cos(b)*Math.cos(a),Math.cos(b)*Math.sin(a)];N.push(n);P.push([n[0]*r,(R0+Math.cos(b)*r)*Math.cos(a),(R0+Math.cos(b)*r)*Math.sin(a)])}
  for(i=0;i<seg;i++)for(j=0;j<10;j++){var q=i*11+j;T.push(q,q+11,q+1,q+1,q+11,q+12)}return this.put(P,N,T,col,M)}
};
/* colours: r,g,b. Muted green greys like a clay render */
var C={frame:[.63,.70,.675],dark:[.47,.53,.51],pad:[.70,.755,.735],chrome:[.80,.85,.835],plate:[.655,.72,.705],light:[.84,.88,.865],rub:[.52,.575,.555],wood:[.74,.765,.73],mat:[.70,.75,.74],blue:[.60,.69,.70],seam:[.52,.575,.555],hole:[.36,.41,.395]};

/* ---------- pose solving ---------- */
var UA,FA;
function blend(at,M){if(at.length===1)return M[at[0][0]];var o=[0,0,0,0,0,0,0,0,0,0,0,0];for(var i=0;i<at.length;i++){var m=M[at[i][0]],w=at[i][1];for(var k=0;k<12;k++)o[k]+=m[k]*w}return o}
var BN={};
function solve(P){
 var J=B.J,M=new Array(B.bones.length),out={J:{}};if(!UA){UA=B.UA;FA=B.FA;B.bones.forEach(function(b,i){BN[b]=i})}
 var root=P.root||[0,.965,-.005],Rp=mm(mm(ry(P.yaw||0),rx(P.lean||0)),rz(P.roll||0));
 var sp=P.sp||0,tw=P.tw||0,lat=P.lat||0;
 var Mp=at(Rp,J.pelvis,root);M[BN.pelvis]=Mp;
 var Rs=mm(Rp,mm(mm(rx(sp*.45),ry(tw*.45)),rz(lat*.45))),js=mp(Mp,J.spine);M[BN.spine]=at(Rs,J.spine,js);
 var Rc=mm(Rs,mm(mm(rx(sp*.55),ry(tw*.55)),rz(lat*.55))),jc=mp(M[BN.spine],J.chest);var Mc=at(Rc,J.chest,jc);M[BN.chest]=Mc;
 var nk=P.nk||0,nt=P.nt||0,nl=P.nl||0;var Rn=mm(Rc,mm(mm(rx(nk*.5),ry(nt*.5)),rz(nl*.5))),jn=mp(Mc,J.neck);M[BN.neck]=at(Rn,J.neck,jn);
 var Rh=mm(Rn,mm(mm(rx(nk*.5),ry(nt*.5)),rz(nl*.5))),jh=mp(M[BN.neck],J.head);M[BN.head]=at(Rh,J.head,jh);
 out.J.pelvis=root;out.J.chest=jc;out.J.neck=jn;out.J.head=mp(M[BN.head],[0,1.80,0]);out.hands={};
 ["L","R"].forEach(function(s){var sg=s==="L"?1:-1,h=P["h"+s]||{},a0=B.arm0[s],d0=a0.d,h0=a0.h,f0=[0,0,1];
  var jcl=mp(Mc,J["clav"+s]),shr=(h.shr!=null?h.shr:P.shr)||0,pro=(h.pro!=null?h.pro:P.pro)||0,el=0,pr=0,Mcl,S,E,W,d1,d2,y1,t1,G=null,flex=0;
  var pole=nrm(h.pole||[sg*.4,-1,-.5]);
  var th0=h.th,dr0=h.dir;if(h.g)G=h.g;if(h.s&&h.g){var Q=M[BN[h.s]];G=mp(Q,h.g);pole=nrm(md(Q,h.pole||[sg*.4,-1,-.5]));if(th0)th0=md(Q,th0);if(dr0)dr0=md(Q,dr0)}
  for(var it=0;it<4;it++){
   var Rcl=mm(Rc,mm(rz(sg*(el+shr)),ry(-sg*(pr+pro))));Mcl=at(Rcl,J["clav"+s],jcl);S=mp(Mcl,J["arm"+s]);
   if(h.ang){/* direct angles in chest space: [flexion, abduction, elbow flex, humeral rotation] */
    var q=h.ang,ab=q[1]*R,fl=q[0]*R,dl=[sg*Math.sin(ab),-Math.cos(ab)*Math.cos(fl),Math.cos(ab)*Math.sin(fl)];d1=nrm(md(Rc,dl));
    var fr=nrm(perp(md(Rc,[0,Math.sin(fl),Math.cos(fl)]),d1)),hx=crs(d1,fr),ro=(q[3]||0)*R*sg;var f1=add(mul(fr,Math.cos(ro)),mul(hx,Math.sin(ro)));flex=q[2]*R;d2=nrm(add(mul(d1,Math.cos(flex)),mul(f1,Math.sin(flex))));
    E=mad(S,d1,UA);W=mad(E,d2,FA);pole=mul(f1,-1);y1=d2}
   else{
    if(!G){G=mad(S,[sg*.12,-1,.05],UA+FA+.07)}
    if(dr0)y1=nrm(dr0);else if(!y1)y1=nrm(sub(G,S));
    var th=th0||[0,0,1];t1=nrm(perp(th,y1));if(len(perp(th,y1))<.05)t1=nrm(perp([0,.3,1],y1));var hh=crs(y1,t1),pn=mul(hh,sg);
    W=h.flat?sub(mad(G,y1,-.062),mul(pn,.020)):sub(mad(G,y1,-.076),mul(pn,.029));
    var d=sub(W,S),L=len(d),mx=UA+FA-.003;if(P.ef){var fz=nrm(md(Rc,[0,-.10,1])),dz=dot(d,fz),rh=len(sub(d,mul(fz,dz))),zm=rh<.25?.25*Math.cos(6.2832*rh):-(rh-.25)*6;if(dz<zm+.3){W=mad(W,fz,.5*(1-(h.nz||0))*(zm-dz+Math.sqrt((dz-zm)*(dz-zm)+.0016)));d=sub(W,S);L=len(d)}}if(L>mx){W=mad(S,d,mx/L);L=mx;d=sub(W,S)}if(L<.09){L=.09}
    var n=mul(d,1/len(d)),a=(UA*UA-FA*FA+L*L)/(2*L),hgt=Math.sqrt(Math.max(0,UA*UA-a*a)),pp=perp(pole,n);if(P.ef){var pm=len(pp),pk=cl(1-pm/.62,0,1);if(pk>0){pk=pk*pk*(3-2*pk);pp=add(mul(pp,1-pk*.55),mul(perp(md(Rc,[sg*.92,-.30,-.24]),n),pk*.85))}}if(len(pp)<1e-3)pp=perp([0,0,-1],n);pp=nrm(pp);
    E=add(mad(S,n,a),mul(pp,hgt));d1=nrm(sub(E,S));d2=nrm(sub(W,E));
    if(!dr0){var wr=(h.wr||0)*R;y1=wr?nrm(add(mul(d2,Math.cos(wr)),mul(mul(crs(d2,nrm(perp(th,d2))),-sg),Math.sin(wr)))):d2}}
   /* shoulder blade follows the upper arm */
   var dl2=mdT(Rc,d1),e=Math.acos(cl(-dl2[1],-1,1))/R;el=cl((e-30)/150,0,1)*30;pr=cl(dl2[2],-1,1)*10;
  }
  var cf=perp(pole,d1),f1b=len(cf)>1e-3?mul(nrm(cf),-1):nrm(perp([0,0,1],d1)),bend=perp(d2,d1);if(len(bend)>.12)f1b=nrm(bend);
  var h1=crs(d1,f1b);M[BN["clav"+s]]=Mcl;M[BN["arm"+s]]=at(f2f(d0,f0,h0,d1,f1b,h1),J["arm"+s],S);
  var da=md(Rcl,d0),fa=md(Rcl,f0),wx=crs(da,d1),cc=dot(da,d1),fs=cc>-.97?add(add(fa,crs(wx,fa)),mul(crs(wx,crs(wx,fa)),1/(1+cc))):f1b;fs=nrm(perp(fs,d1));var tq=Math.atan2(dot(crs(fs,f1b),d1),dot(fs,f1b)),te=.5*Math.sin(tq),ft=add(mul(fs,Math.cos(te)),mul(crs(d1,fs),Math.sin(te)));M[BN["armT"+s]]=at(f2f(d0,f0,h0,d1,ft,crs(d1,ft)),J["arm"+s],S);
  var f2=crs(h1,d2);M[BN["fore"+s]]=at(f2f(d0,f0,h0,d2,f2,h1),J["fore"+s],E);
  if(h.ang){var tw2=(h.sup||0)*R;/* supination from neutral */t1=nrm(add(mul(f2,Math.cos(tw2)),mul(h1,sg*-Math.sin(tw2))));var wr2=(h.wr||0)*R;y1=wr2?nrm(add(mul(d2,Math.cos(wr2)),mul(mul(crs(d2,t1),-sg),Math.sin(wr2)))):d2}
  var t2=nrm(perp(t1,d2));if(len(perp(t1,d2))<.05)t2=f2;
  M[BN["hand"+s]]=at(f2f(d0,f0,h0,d2,t2,crs(d2,t2)),J["hand"+s],W);
  var ty=nrm(perp(t1,y1)),hy=crs(y1,ty),Hm=at(f2f(d0,f0,h0,y1,ty,hy),J["hand"+s],W);
  out.hands[s]={M:mm(Hm,at(rz(sg*45),[0,0,0],J["hand"+s])),k:h.k||(h.flat?"flat":(h.g||h.grip)?"grip":"rest"),g:add(add(W,mul(y1,.076)),mul(hy,sg*.029)),y:y1,t:ty,n:mul(hy,sg)};
  out.J["sh"+s]=S;out.J["el"+s]=E;out.J["wr"+s]=W});
 ["L","R"].forEach(function(s){var sg=s==="L"?1:-1,f=P["f"+s]||{},H=mp(Mp,J["thigh"+s]),K0=J["shank"+s],A0=J["foot"+s],T0=J["thigh"+s],l1=len(sub(K0,T0)),l2=len(sub(A0,K0));
  var ty=(f.ty!=null?f.ty:9)*sg,up=nrm(f.up||[0,1,0]),fw=f.fw?nrm(perp(f.fw,up)):nrm(perp([Math.sin(ty*R),0,Math.cos(ty*R)],up)),Rf=f2f([0,1,0],[0,0,1],[1,0,0],up,fw,crs(up,fw)),Rt=Rf,A,toe;
  var hl=f.heel||0,B0=J["toe"+s];
  if(f.a){A=f.a;Rf=mm(Rf,rx(hl));Rt=Rf}
  else{var S0=[A0[0],0,.04],p=f.p||[sg*.13,0,.02],ball=add(p,md(Rf,sub(B0,S0)));Rf=mm(Rf,rx(hl));A=add(ball,md(Rf,sub(A0,B0)));if(f.flex===0)Rt=Rf}
  var hip=H,d,L;
  if(f.ang){/* hip flexion, abduction, knee flexion in pelvis space */var q=f.ang,ab=q[1]*R,fl=q[0]*R;var d1=nrm(md(Rp,[sg*Math.sin(ab),-Math.cos(ab)*Math.cos(fl),Math.cos(ab)*Math.sin(fl)])),fr=nrm(perp(md(Rp,[0,Math.sin(fl),Math.cos(fl)]),d1));if(q[3]){var hx=crs(d1,fr),r0=q[3]*R*sg;fr=nrm(add(mul(fr,Math.cos(r0)),mul(hx,Math.sin(r0))))}var kf=q[2]*R,d2=nrm(add(mul(d1,Math.cos(kf)),mul(fr,-Math.sin(kf))));var K=mad(H,d1,l1);A=mad(K,d2,l2);var h1=crs(d1,fr),f1=fr;
   if(!f.fix){var fd=nrm(crs(h1,d2)),pt=(f.pt||0)*R;var u2=nrm(add(mul(d2,-Math.cos(pt)),mul(fd,Math.sin(pt)))),w2=nrm(add(mul(fd,Math.cos(pt)),mul(d2,Math.sin(pt))));Rf=f2f([0,1,0],[0,0,1],[1,0,0],u2,w2,crs(u2,w2));Rt=Rf}}
  else{d=sub(A,H);L=len(d);var mx=l1+l2-.002;if(L>mx){A=mad(H,d,mx/L);L=mx;d=sub(A,H)}var n=mul(d,1/L),a=(l1*l1-l2*l2+L*L)/(2*L),hg=Math.sqrt(Math.max(0,l1*l1-a*a)),pl=f.pole||add(mul(fw,1),[sg*.05,0,0]),pp=perp(pl,n);if(P.ef){pl=nrm(pl);pp=perp(pl,n);var pm=len(pp),pk=cl(1-pm/.70,0,1);if(pk>0){pk=pk*pk*(3-2*pk);pp=add(mul(pp,1-pk*.8),mul(perp(md(Rp,[sg*.20,.70,1]),n),pk*.8))}}if(len(pp)<1e-3)pp=perp(md(Rp,[0,0,1]),n);pp=nrm(pp);var K=add(mad(H,n,a),mul(pp,hg)),d1=nrm(sub(K,H)),d2=nrm(sub(A,K)),f1=perp(pp,d1),bk=perp(d2,d1);if(len(bk)>.12)f1=mul(bk,-1);f1=nrm(f1);var h1=crs(d1,f1)}
  var a0=nrm(sub(K0,T0)),b0=nrm(perp([0,0,1],a0)),c0=crs(a0,b0);M[BN["thigh"+s]]=at(f2f(a0,b0,c0,d1,f1,h1),T0,H);
  var a2=nrm(sub(A0,K0)),b2=nrm(perp([0,0,1],a2)),c2=crs(a2,b2),f2=crs(h1,d2);M[BN["shank"+s]]=at(f2f(a2,b2,c2,d2,f2,h1),K0,K);
  M[BN["foot"+s]]=at(Rf,A0,A);var tj=mp(M[BN["foot"+s]],B0);M[BN["toe"+s]]=at(Rt,B0,tj);
  out.J["hip"+s]=H;out.J["kn"+s]=K;out.J["an"+s]=A;out.J["to"+s]=tj});
 out.M=M;return out}
/* one affine matrix per muscle: endpoints follow their bones, belly thickens as it shortens */
function muscles(S,T,flexAmt){var M=S.M,pr=B.prims;for(var i=0;i<pr.length;i++){var p=pr[i],o=i*12,m;
  if(!p.str){m=blend(p.aa,M);if(p.ab!==p.aa&&JSON.stringify&&p.same===undefined)p.same=JSON.stringify(p.aa)===JSON.stringify(p.ab);if(!p.same){var m2=blend(p.ab,M);m=m.map(function(x,k){return (x+m2[k])/2})}for(var k=0;k<12;k++)T[o+k]=m[k];continue}
  var Ma=blend(p.aa,M),Mb=blend(p.ab,M),A=mp(Ma,p.a),E=mp(Mb,p.b),d=sub(E,A),L=len(d)||1e-6,d1=mul(d,1/L),n1=perp(add(md(Ma,p.n0),md(Mb,p.n0)),d1);if(len(n1)<.05)n1=perp(md(Ma,p.n0),d1);n1=nrm(n1);var s1=crs(d1,n1),sl=cl(L/p.L,.5,1.7),sq=cl(Math.pow(sl,sl>1?-1.05:-.6),.52,1.28),sw=cl(Math.pow(sl,-.35),.84,1.15);
  for(var r=0;r<3;r++){for(var c=0;c<3;c++)T[o+r*4+c]=d1[r]*sl*p.dir[c]+sq*n1[r]*p.n0[c]+sw*s1[r]*p.s0[c];T[o+r*4+3]=A[r]-(T[o+r*4]*p.a[0]+T[o+r*4+1]*p.a[1]+T[o+r*4+2]*p.a[2])}}}

/* one skin point in the current pose */
function skin(o,T){var b=o*44,f=BM.f,u=BM.u,i8=BM.i8,x=f[o*11],y=f[o*11+1],z=f[o*11+2],a=i8[b+12]/127,c=i8[b+13]/127,d=i8[b+14]/127,p=[0,0,0],n=[0,0,0],s=0;for(var q=0;q<8;q++){var w=u[b+24+q];if(!w)continue;var k=u[b+16+q]*12;s+=w;for(var r=0;r<3;r++){var j=k+r*4;p[r]+=w*(T[j]*x+T[j+1]*y+T[j+2]*z+T[j+3]);n[r]+=w*(T[j]*a+T[j+1]*c+T[j+2]*d)}}return {p:mul(p,1/s),n:nrm(n)}}

/* ---------- WebGL ---------- */
var VB=`#version 300 es
precision highp float;precision highp int;
layout(location=0)in vec3 aP;layout(location=1)in vec4 aN;layout(location=2)in uvec4 aI;layout(location=3)in uvec4 aJ;layout(location=4)in vec4 aW;layout(location=5)in vec4 aX;layout(location=6)in uvec4 aL;layout(location=7)in vec4 aM;layout(location=8)in float aF;layout(location=9)in vec2 aO;
uniform sampler2D uT;uniform mat4 uV;uniform mat4 uS;uniform float uA[24];
uniform vec4 uX[18];uniform float uSh;uniform float uHl;
float ga(float x,float w){x/=w;return exp(-x*x);}
float earm(vec3 r){float x=abs(r.x);vec2 q=vec2((r.z+.013+(r.y-1.683)*.18)/.0235,(r.y-1.683)/.0365);return smoothstep(1.12,.92,length(q))*smoothstep(.0660,.0700,x);}
/* where hair grows, measured on the resting head */
float hln(vec3 r){float x=abs(r.x),z=r.z,hy=z>.045?mix(1.728,1.752,smoothstep(.045,.080,z)):z>.0?mix(1.672,1.728,smoothstep(.014,.042,z)):mix(1.622,1.672,smoothstep(-.080,-.004,z)),tq=(x-.052)/.016;return hy+.010*uX[2].y+(.004+.012*uX[15].y)*ga(x-.040,.017)*smoothstep(.040,.064,z)-(.003+.004*uX[15].y)*ga(x,.018)*smoothstep(.06,.08,z)+.011*exp(-tq*tq)*smoothstep(.040,.064,z);}
float fad(vec3 r){return smoothstep(-.002,mix(.010,max(uX[11].w,.004),1.-smoothstep(.030,.072,r.z)),r.y-hln(r));}
float scalp(vec3 r){float x=abs(r.x),z=r.z,y=r.y,hy=hln(r);float e=smoothstep(hy-.003,hy+.004,y);
 e*=1.-earm(r);return e*step(x,.115)*step(1.60,y);}
float beard(vec3 r){float x=abs(r.x),z=r.z,y=r.y;float top=z<.030?1.672:mix(1.668,1.628,smoothstep(.030,.066,z));if(z>.062)top=mix(top,1.612,smoothstep(.062,.074,z)*(1.-smoothstep(.018,.034,x)));
 float lo=mix(1.612,1.556,smoothstep(.012,.058,z));float b=smoothstep(top+.004,top-.004,y)*smoothstep(lo-.004,lo+.008,y)*(1.-earm(r))*smoothstep(.000,.012,z)*step(x,.085);
 float mq=x/.034;float mu=smoothstep(1.06,.90,mq)*smoothstep(1.6245-.017*mq*mq*mq,1.6275-.017*mq*mq*mq,y)*smoothstep(1.6430-.011*mq*mq,1.6385-.011*mq*mq,y)*step(.060,z)*(1.-.5*ga(x,.003));b=max(b,mu);
 float so=smoothstep(.040,.030,x)*smoothstep(1.606,1.603,y)*step(.05,z);b=max(b,so*smoothstep(1.552,1.566,y));
 b*=1.-ga(x,.026)*ga(y-1.6175,.0085)*step(.06,z);
 if(uX[2].z>.5&&uX[2].z<1.5)b*=max(smoothstep(.036,.028,x)*step(.045,z),0.);return b;}
/* hair length in metres for each style */
float hlen(vec3 r){float s=uX[1].w,y=r.y,x=abs(r.x),z=r.z,up=smoothstep(1.700,1.752,y);
 if(s<.5)return 0.;if(s<1.5)return .0032;if(s<2.5)return mix(.0040,.0095,up);if(s<3.5)return mix(.0013,.0150,smoothstep(1.712,1.762,y));if(s<4.5)return mix(.0030,.0230,smoothstep(1.705,1.762,y));if(s<5.5)return .0085;if(s<6.5)return .0075*smoothstep(.15,.5,abs(fract(x*58.+.0)-.5)*2.);if(s<7.5)return mix(.0009,.030*smoothstep(.030,.014,x),smoothstep(1.70,1.735,y));if(s<8.5)return mix(.0090,.0170,up);if(s<9.5)return mix(.0014,.0175,smoothstep(1.722,1.765,y));return mix(.0022,.0150,smoothstep(1.708,1.755,y));}

void shape(inout vec3 p,inout vec3 n){if(uX[0].w<.5)return;float ax=abs(p.x),sx=p.x<0.?-1.:1.,y=p.y;vec3 r=p;
 float hd=smoothstep(1.540,1.585,y)*step(ax,.15),hand=smoothstep(.47,.52,ax),foot=1.-smoothstep(.10,.17,y),kn=ga(y-.500,.045)*step(ax,.2);
 float b=uX[5].x,fr=uX[9].x,up=smoothstep(1.05,1.30,y);vec3 P0=p;
 {vec2 c=vec2(sx*mix(.107,.0925,smoothstep(.10,.80,y)),-.005);p.xz+=(P0.xz-c)*b*.112*(1.-foot)*(1.-kn*.5)*(1.-smoothstep(.74,.97,y))*step(ax,.26);}
 {float w=smoothstep(.84,1.00,y)*(1.-hd)*(1.-smoothstep(.20,.42,ax)),kx=b*.040+fr*mix(.010,.078,up),kz=b*.060+fr*mix(.012,.070,up);p.x+=sx*min(ax,.178)*kx*w;p.z+=(P0.z+.012)*kz*w;}
 {vec3 ad=vec3(.70711,-.70711,0.),q=vec3(ax-.178,y-1.448,P0.z+.012);float s=dot(q,ad);vec3 rv=q-ad*s;float w=smoothstep(-.02,.085,s)*(1.-smoothstep(.40,.54,s))*(1.-smoothstep(.075,.165,length(rv)))*(b*.155+fr*.055)*mix(1.,.70,smoothstep(.20,.34,s));rv.x*=sx;p+=rv*w;}
 {float nk=smoothstep(1.46,1.53,y)*(1.-smoothstep(1.535,1.625,y))*(1.-smoothstep(.070,.140,ax)),k2=b*.045+fr*.085;p.x+=P0.x*k2*nk;p.z+=(P0.z+.012)*k2*nk;p.y+=(max(b,0.)*.35+fr)*.0075*ga(ax-.080,.050)*smoothstep(1.40,1.47,y)*(1.-smoothstep(1.50,1.56,y));}
 {float hz=1.-.018*fr;vec3 pv=vec3(0.,1.565,-.012);p=mix(p,pv+(p-pv)*hz,smoothstep(1.535,1.590,y)*step(ax,.15));}
 {float lim=.013*(1.-smoothstep(.79,.87,y))*smoothstep(.30,.42,y);if(ax<.2&&p.x*sx<lim)p.x=sx*mix(p.x*sx,lim,step(.001,lim));}
 float be=ga(y-1.080,.105)*step(ax,.19);p.z+=be*uX[5].y*(.050*smoothstep(-.02,.10,p.z)-.010*smoothstep(.0,-.08,p.z));p.x+=sx*be*uX[5].y*.022*smoothstep(.03,.12,ax);
 float jw=smoothstep(1.672,1.610,y)*smoothstep(1.545,1.575,y)*step(ax,.10);p.x*=1.+uX[6].x*.10*jw;p.z+=uX[6].x*.004*jw*smoothstep(.06,.09,p.z);
 p.x*=1.+uX[6].z*.055*hd;float no=ga(r.x,.020)*ga(y-1.657,.018)*smoothstep(.080,.098,r.z);p.x*=1.+uX[6].y*.34*no;p.z+=uX[6].y*.0045*no;float br=ga(y-1.710,.009)*smoothstep(.07,.088,r.z)*step(ax,.06);p.z+=uX[6].w*.0035*br;
 if(hd>0.){float z=r.z,sf=smoothstep(.0,.055,z);vec4 A=uX[12],B=uX[13],C=uX[14];
  p.y-=A.x*.0125*smoothstep(1.692,1.590,y)*smoothstep(1.500,1.580,y)*smoothstep(-.045,.045,z);p.y+=A.y*.013*smoothstep(1.705,1.795,y);p.x*=1.-A.y*.030*smoothstep(1.70,1.78,y);
  p.z+=A.z*.0105*ga(y-1.584,.024)*ga(r.x,.036)*sf;p.x*=1.+A.w*.30*ga(y-1.580,.026)*sf;
  p.x+=sx*B.x*.0085*ga(y-1.612,.026)*ga(z-.018,.034)*smoothstep(.03,.055,ax);
  p.x+=sx*B.y*.0060*ga(y-1.667,.015)*ga(z-.050,.030)*smoothstep(.03,.05,ax);p.z+=B.y*.0025*ga(y-1.668,.013)*ga(ax-.045,.016)*sf;
  {float hc=B.z*ga(y-1.634,.017)*ga(z-.052,.026)*smoothstep(.028,.05,ax);p.x-=sx*hc*.0068;p.z-=hc*.0022;}
  {float nz=smoothstep(.076,.094,z),nt=nz*ga(r.x,.017)*ga(y-1.654,.016),nr=nz*ga(r.x,.013)*ga(y-1.678,.011);p.z+=C.x*.0080*nt+C.y*.0042*nr;p.y-=C.x*.0026*nt;p.x+=C.z*.0042*nz*ga(r.x,.020)*ga(y-1.662,.017);p.x*=1.+C.y*.16*nr;}
  p.z+=C.w*.0034*ga(y-1.6175,.0095)*ga(r.x,.024)*sf;p.z-=(.0012+B.w*.0022)*ga(ax-.0345,.017)*ga(y-1.697,.0095)*sf;
  {float e=earm(r);p.x+=sx*uX[15].w*.0055*e;p.z+=uX[15].w*.0016*sin(y*420.)*e;}}
 /* build: [16] chest, back, shoulders, arms; [17] legs, waist, neck, beard length */
 {vec4 D=uX[16],F=uX[17];float tk=(1.-smoothstep(.165,.235,ax))*(1.-hd);
  p.x+=sx*D.y*.021*ga(y-1.265,.095)*smoothstep(.05,.15,ax)*tk;p.z-=D.y*.010*ga(y-1.33,.10)*smoothstep(-.01,-.07,r.z)*tk;
  p.z+=D.x*.0165*ga(y-1.335,.062)*smoothstep(.015,.085,r.z)*tk;p.x*=1.+F.y*.085*ga(y-1.075,.095)*tk;
  vec3 ad=vec3(.70711,-.70711,0.),q=vec3(ax-.178,y-1.448,r.z+.012);float sa=dot(q,ad);vec3 rv=q-ad*sa;float w=(1.-smoothstep(.075,.165,length(rv)))*(D.z*.17*ga(sa-.055,.075)+D.w*.17*ga(sa-.185,.085)+D.w*.10*ga(sa-.345,.075));rv.x*=sx;p+=rv*w*(1.-hd);
  vec2 lc=vec2(sx*mix(.107,.0925,smoothstep(.10,.80,y)),-.005);p.xz+=(r.xz-lc)*F.x*(.11*ga(y-.70,.16)+.13*ga(y-.36,.10))*step(ax,.26);
  float nk=smoothstep(1.45,1.52,y)*(1.-smoothstep(1.545,1.625,y))*(1.-smoothstep(.070,.140,ax));p.x+=r.x*F.z*.13*nk;p.z+=(r.z+.012)*F.z*.13*nk;}
 if(uSh>.5&&uSh<1.5){/* shorts: cloth stands off the leg and widens to the hem */
  float hem=uX[3].w,wst=uX[4].w,t=clamp((.90-y)/max(.05,.90-hem),0.,1.),lg=smoothstep(.905,.835,y);
  vec2 c1=vec2(0.,-.008),q1=p.xz-c1;vec2 rad1=vec2(.167+.015*max(uX[5].x,0.)+uX[5].y*.024,.119+.015*max(uX[5].x,0.)+uX[5].y*.034);float l1=length(q1/rad1);float hug=mix(.70,1.,smoothstep(wst-.012,wst-.085,y));vec2 o1=c1+q1/max(l1,.001)*max(l1,hug);
  float lr=mix(.101,.1035+.0075*uX[8].w,t)+.017*max(uX[5].x,0.);vec2 c2=vec2(sx*mix(.092,.103,t),mix(-.004,.004,t)),q2=p.xz-c2;float l2=length(q2);vec2 o2=c2+q2/max(l2,.001)*max(l2+.004,lr);if(o2.x*sx<.003)o2.x=sx*.003;
  vec2 o=mix(o1,o2,lg);vec2 n1=normalize(q1/(rad1*rad1)),n2=normalize(q2+1e-5);vec3 nn=normalize(vec3(mix(n1,n2,lg),.06));nn=vec3(nn.x,-.04,nn.y);p.xz=o+normalize(o-mix(c1,c2,lg)+1e-5)*.005;n=normalize(mix(n,nn,.88));if(y>wst-.03)p.xz+=n.xz*.002;}
 else if(uSh>3.5){vec3 bc=vec3(sx*.1285,.006,.072),rd=vec3(.0565,.064,.122),a=p+n*(.0062+.0035*smoothstep(.255,.280,y)),d=(p-bc)/rd;float l=length(d),wf=smoothstep(.012,.062,r.z)*(1.-smoothstep(.072,.110,y));vec3 e=bc+(p-bc)/max(l,.05)*max(l+.02,1.),m1=mix(a,e,wf);n=normalize(mix(n,normalize((m1-bc)/(rd*rd)),wf));m1.y=max(m1.y,-.001);p=m1;}
 else if(uSh>2.5){p+=n*(.0045+.004*uX[7].w*(1.-hand));}
 else if(uSh>1.5){float s=scalp(r),L=hlen(r)*s*mix(.08,1.,fad(r)),B=beard(r)*(uX[2].x>2.5?.0150*(1.+uX[17].w):uX[2].x>1.5?.0060*(1.+uX[17].w*.5):.0)*step(.5,uX[2].x);if(r.y<1.60&&uX[2].x>2.5)B*=1.+.7*smoothstep(1.60,1.57,r.y);L*=1.+(uX[1].w<1.5?0.:.26)*sin(r.x*330.+2.*sin(r.z*210.))*sin(r.z*290.+r.y*170.+sin(r.x*120.));float k=max(L,B);
  vec3 g=B>L?vec3(0,-.45,.05):uX[1].w>4.5&&uX[1].w<5.5?vec3(0,.05,-1.1):uX[1].w>1.5&&uX[1].w<3.5?vec3(.12*sx,.15,.22):uX[1].w>9.5?vec3(0.,-.18,.75):uX[1].w>8.5?vec3(.80,-.05,.10):vec3(0);p+=n*k*uHl*(1.-.35*dot(g,g)*uHl*.4)+g*k*uHl*uHl*.8;n=normalize(n+g*.35*uHl);}
}
out vec3 vP;out vec3 vN;out vec4 vC;out vec4 vS;out vec3 vR;out float vF;
void m(uint i,float w,inout vec4 a,inout vec4 b,inout vec4 c){int k=int(i)*3;a+=w*texelFetch(uT,ivec2(k,0),0);b+=w*texelFetch(uT,ivec2(k+1,0),0);c+=w*texelFetch(uT,ivec2(k+2,0),0);}
void main(){vec4 a=vec4(0),b=vec4(0),c=vec4(0);m(aI.x,aW.x,a,b,c);m(aI.y,aW.y,a,b,c);m(aI.z,aW.z,a,b,c);m(aI.w,aW.w,a,b,c);
 if(aX.x>0.){m(aJ.x,aX.x,a,b,c);m(aJ.y,aX.y,a,b,c);}if(aX.z>0.){m(aJ.z,aX.z,a,b,c);m(aJ.w,aX.w,a,b,c);}
 float s=1./dot(aW+aX,vec4(1));vec3 rp=aP,rn=aN.xyz;shape(rp,rn);vec4 p=vec4(rp,1);vec3 q=vec3(dot(a,p),dot(b,p),dot(c,p))*s;vec3 x=vec3(a.x,b.x,c.x),y=vec3(a.y,b.y,c.y),z=vec3(a.z,b.z,c.z);vec3 n=rn;
 vN=normalize(cross(y,z)*n.x+cross(z,x)*n.y+cross(x,y)*n.z);vP=q;vR=aP;
 float g=uA[int(aL.x)]*aM.x+uA[int(aL.y)]*aM.y+uA[int(aL.z)]*aM.z+uA[int(aL.w)]*aM.w;
 vC=vec4(g,aN.w,aO.y,aO.x);vF=aF*1e-5;vS=uS*vec4(q+vN*.009,1);gl_Position=uV*vec4(q,1);}`;
var VE=`#version 300 es
precision highp float;layout(location=0)in vec3 aP;layout(location=1)in vec3 aN;layout(location=2)in vec3 aC;uniform mat4 uV;uniform mat4 uS;uniform vec4 uM[3];out vec3 vP;out vec3 vN;out vec4 vC;out vec4 vS;out vec3 vR;out float vF;
void main(){vec4 p=vec4(aP,1);vec3 q=vec3(dot(uM[0],p),dot(uM[1],p),dot(uM[2],p));vec3 x=vec3(uM[0].x,uM[1].x,uM[2].x),y=vec3(uM[0].y,uM[1].y,uM[2].y),z=vec3(uM[0].z,uM[1].z,uM[2].z);
 vN=normalize(x*aN.x/dot(x,x)+y*aN.y/dot(y,y)+z*aN.z/dot(z,z));vP=q;vR=aP;vF=0.;vC=vec4(aC,1.);vS=uS*vec4(q+vN*.006,1);gl_Position=uV*vec4(q,1);}`;
var FS=`#version 300 es
precision highp float;precision highp sampler2DShadow;
in vec3 vP;in vec3 vN;in vec4 vC;in vec4 vS;in vec3 vR;in float vF;
uniform sampler2DShadow uD;uniform vec3 uE;uniform vec3 uL;uniform float uK;uniform float uQ;uniform vec3 uB;uniform vec3 uH;uniform vec3 uG;uniform float uF;uniform float uN;out vec4 o;
uniform vec4 uX[18];uniform float uSh;uniform float uHl;
float ga(float x,float w){x/=w;return exp(-x*x);}
float earm(vec3 r){float x=abs(r.x);vec2 q=vec2((r.z+.013+(r.y-1.683)*.18)/.0235,(r.y-1.683)/.0365);return smoothstep(1.12,.92,length(q))*smoothstep(.0660,.0700,x);}
/* where hair grows, measured on the resting head */
float hln(vec3 r){float x=abs(r.x),z=r.z,hy=z>.045?mix(1.728,1.752,smoothstep(.045,.080,z)):z>.0?mix(1.672,1.728,smoothstep(.014,.042,z)):mix(1.622,1.672,smoothstep(-.080,-.004,z)),tq=(x-.052)/.016;return hy+.010*uX[2].y+(.004+.012*uX[15].y)*ga(x-.040,.017)*smoothstep(.040,.064,z)-(.003+.004*uX[15].y)*ga(x,.018)*smoothstep(.06,.08,z)+.011*exp(-tq*tq)*smoothstep(.040,.064,z);}
float fad(vec3 r){return smoothstep(-.002,mix(.010,max(uX[11].w,.004),1.-smoothstep(.030,.072,r.z)),r.y-hln(r));}
float scalp(vec3 r){float x=abs(r.x),z=r.z,y=r.y,hy=hln(r);float e=smoothstep(hy-.003,hy+.004,y);
 e*=1.-earm(r);return e*step(x,.115)*step(1.60,y);}
float beard(vec3 r){float x=abs(r.x),z=r.z,y=r.y;float top=z<.030?1.672:mix(1.668,1.628,smoothstep(.030,.066,z));if(z>.062)top=mix(top,1.612,smoothstep(.062,.074,z)*(1.-smoothstep(.018,.034,x)));
 float lo=mix(1.612,1.556,smoothstep(.012,.058,z));float b=smoothstep(top+.004,top-.004,y)*smoothstep(lo-.004,lo+.008,y)*(1.-earm(r))*smoothstep(.000,.012,z)*step(x,.085);
 float mq=x/.034;float mu=smoothstep(1.06,.90,mq)*smoothstep(1.6245-.017*mq*mq*mq,1.6275-.017*mq*mq*mq,y)*smoothstep(1.6430-.011*mq*mq,1.6385-.011*mq*mq,y)*step(.060,z)*(1.-.5*ga(x,.003));b=max(b,mu);
 float so=smoothstep(.040,.030,x)*smoothstep(1.606,1.603,y)*step(.05,z);b=max(b,so*smoothstep(1.552,1.566,y));
 b*=1.-ga(x,.026)*ga(y-1.6175,.0085)*step(.06,z);
 if(uX[2].z>.5&&uX[2].z<1.5)b*=max(smoothstep(.036,.028,x)*step(.045,z),0.);return b;}
/* hair length in metres for each style */
float hlen(vec3 r){float s=uX[1].w,y=r.y,x=abs(r.x),z=r.z,up=smoothstep(1.700,1.752,y);
 if(s<.5)return 0.;if(s<1.5)return .0032;if(s<2.5)return mix(.0040,.0095,up);if(s<3.5)return mix(.0013,.0150,smoothstep(1.712,1.762,y));if(s<4.5)return mix(.0030,.0230,smoothstep(1.705,1.762,y));if(s<5.5)return .0085;if(s<6.5)return .0075*smoothstep(.15,.5,abs(fract(x*58.+.0)-.5)*2.);if(s<7.5)return mix(.0009,.030*smoothstep(.030,.014,x),smoothstep(1.70,1.735,y));if(s<8.5)return mix(.0090,.0170,up);if(s<9.5)return mix(.0014,.0175,smoothstep(1.722,1.765,y));return mix(.0022,.0150,smoothstep(1.708,1.755,y));}

float hh(vec3 p){p=fract(p*.3183099+.1);p*=17.;return fract(p.x*p.y*p.z*(p.x+p.y+p.z));}
float no3(vec3 x){vec3 i=floor(x),f=fract(x);f=f*f*(3.-2.*f);return mix(mix(mix(hh(i),hh(i+vec3(1,0,0)),f.x),mix(hh(i+vec3(0,1,0)),hh(i+vec3(1,1,0)),f.x),f.y),mix(mix(hh(i+vec3(0,0,1)),hh(i+vec3(1,0,1)),f.x),mix(hh(i+vec3(0,1,1)),hh(i+vec3(1,1,1)),f.x),f.y),f.z);}
/* skin, eyes, brows, lips and stubble, painted on the resting body so they move with it */
vec3 skinc(vec3 r,out float wet){float x=abs(r.x),y=r.y,z=r.z;vec3 c=uX[0].rgb;wet=0.;float px=length(fwidth(r));
 float m=no3(r*26.)*.6+no3(r*70.)*.4;c*=vec3(.90,.875,.85)*(.90+.20*m);{float f2=no3(r*210.);c*=mix(1.,.93+.14*f2,smoothstep(.0030,.0008,px));}{float ch=uX[15].z;if(ch>.01&&y>1.0&&y<1.46&&x<.15&&z>.02){float a=ga(x,.055)*smoothstep(1.24,1.31,y)*smoothstep(1.44,1.40,y)+.8*ga(x-.05,.045)*ga(y-1.345,.035)+.7*ga(x,.011)*smoothstep(1.30,1.22,y);c=mix(c,uX[1].rgb*.7,clamp(a*ch*(.25+.75*no3(r*vec3(330.,150.,330.))),0.,.75));}}float red=0.;
 if(y>1.54&&x<.12){red+=.55*ga(x-.038,.022)*ga(y-1.655,.022)*step(.04,z)+.6*ga(x,.018)*ga(y-1.652,.014)*step(.085,z)+.5*earm(r);}
 red+=.45*ga(y-.500,.035)*step(x,.2)*step(.03,z)+.35*(1.-smoothstep(.02,.07,y));c=mix(c,c*vec3(1.13,.80,.74),clamp(red,0.,1.)*.75);
 /* nipples */float ni=length(vec3(x-.104,y-1.318,0.));c=mix(c,c*vec3(.78,.58,.53),smoothstep(.0135,.0095,ni)*step(.03,z)*step(x,.18));
 if(y>1.56&&x<.075&&z>.045){
  /* lips */float ly=y-1.6175,lw=.0245*(1.-.15*step(0.,ly)),lh=(1.+uX[14].w*.42)*(ly>0.?.0052+.0012*cos(x*260.):.0068)*(1.-pow(min(1.,x/lw),2.2));float lp=smoothstep(.0012+px,-.0004,abs(ly)-lh)*step(x,lw)*step(.066,z);c=mix(c,mix(c*vec3(.86,.60,.58),vec3(.52,.24,.22),.25),lp*.8);c*=1.-.62*smoothstep(.0011+px*.6,.0002,abs(ly+.0004*cos(x*160.)))*smoothstep(.0265,.021,x)*step(.066,z);
  /* eyes */float ex=(x-.0345),ey=y-1.6955+ex*-.04;float up=.0062*(1.-.30*uX[13].w)*sqrt(max(0.,1.-pow(ex/.0148,2.))),dn=.0044*(1.-.22*uX[13].w)*sqrt(max(0.,1.-pow(ex/.0148,2.)));float in1=smoothstep(px*.7+.0003,-.0003,ey-up*.92)*smoothstep(px*.7+.0003,-.0003,-ey-dn)*step(abs(ex),.0148);
  c*=1.-.34*ga(ex,.022)*ga(ey-.0065,.0075);c*=1.-.16*ga(ex,.018)*ga(ey+.010,.006);
  {float ag=uX[15].y,dk=0.;
   dk+=.80*smoothstep(1.,.35,length(vec2((x-.0085)/.0062,(y-1.6405)/.0034)))*step(.078,z);
   dk+=.30*ga(y-1.6365,.004)*ga(x,.013);dk+=.26*ga(y-1.6015,.0045)*ga(x,.018);dk+=.30*ga(x-.0275,.0035)*ga(y-1.6165,.006);
   float nl0=x-(.0195+(1.652-y)*.50);dk+=(.16+.30*ag)*ga(nl0,.0030)*smoothstep(1.614,1.624,y)*smoothstep(1.655,1.645,y);
   float bg0=ey+.0105+ex*ex*9.;dk+=(.12+.30*ag)*ga(bg0,.0018)*ga(ex,.014);
   dk+=(.05+.34*ag)*(ga(y-1.7285+.0015*sin(x*70.),.0011)+ga(y-1.7360+.0012*sin(x*55.+1.),.0011)+.8*ga(y-1.7430,.0010))*ga(x,.034);
   dk+=(.08+.34*ag)*ga(x-.0055,.0011)*ga(y-1.7110,.007);dk+=.30*ag*ga(ex-.0205,.004)*(ga(ey-.002-(ex-.017)*.35,.0010)+ga(ey+.003+(ex-.017)*.35,.0010));
   c*=mix(vec3(1.),vec3(.50,.36,.33),clamp(dk,0.,1.));}
  vec3 eye=vec3(.80,.78,.75)*(1.-.35*smoothstep(-.001,.0065,ey));float ir=length(vec2(ex,ey-.0006));eye=mix(eye,uX[8].rgb*(.75+.5*smoothstep(.002,-.004,ey)),smoothstep(.0062+px*.5,.0054,ir));eye=mix(eye,vec3(.02),smoothstep(.0030+px*.4,.0022,ir));eye=mix(eye,vec3(1.),smoothstep(.0014+px*.4,.0006,length(vec2(r.x-(r.x<0.?-1.:1.)*.0345+.0020,ey-.0030)))*.95);
  c=mix(c,eye,in1);float lid=smoothstep(.0014+px*.8,.0003,abs(ey-up*.92))*step(abs(ex),.0155);c=mix(c,vec3(.05,.035,.03),lid*.9);c=mix(c,c*.62,smoothstep(.0010+px*.7,.0002,abs(ey+dn))*step(abs(ex),.0148)*.6);wet=in1;
  /* brows */float bx=(x-.036)/.0215,byy=1.7105-.0012*uX[13].w+.0030*uX[15].x*bx+.0035*(1.-pow(bx-.35,2.)*1.4);float bw=.0040*(1.+uX[2].w*.6)*(1.-.55*smoothstep(-.2,1.,bx));float brw=smoothstep(bw+px*.8,bw*.35,abs(y-byy))*smoothstep(1.06,.86,abs(bx));brw*=.70+.45*no3(vec3(r.x*900.,y*300.,1.));c=mix(c,uX[1].rgb*.55,clamp(brw,0.,1.)*.90);}
 /* shaved or cropped hair colours the skin under it */
 if(y>1.53&&x<.125){float sc=scalp(r-vec3(0.,.0075*no3(r*190.),0.))*(uX[1].w<.5?.10:uX[1].w<1.5?.80:uX[1].w>5.5&&uX[1].w<6.5?.55+.4*step(.3,abs(fract(x*58.)-.5)*2.):.98)*mix(.16,1.,fad(r));if(uX[1].w>2.5&&uX[1].w<3.5||uX[1].w>6.5&&uX[1].w<7.5)sc*=mix(.50,1.,smoothstep(1.67,1.755,y));if(uX[1].w>2.5&&uX[1].w<3.5)sc*=mix(.25,1.,smoothstep(1.645,1.72,y));
 float bj=no3(r*150.)-.5,bg=no3(r*430.),bs=beard(r+vec3(.006,.010,0.)*bj);float bd=uX[2].x>.5?(uX[2].x<1.5?bs*(.30+.34*bg)*mix(.55,1.,smoothstep(1.668,1.630,y)):clamp(beard(r+vec3(.003,.005,0.)*bj)*1.1,0.,.93)):bs*.10;c=mix(c,uX[1].rgb*.62,clamp(max(sc,bd),0.,1.));}
 return c;}

float sh(){vec3 p=vS.xyz/vS.w*.5+.5;if(p.x<0.||p.x>1.||p.y<0.||p.y>1.)return 1.;float s=0.;for(int i=0;i<12;i++){float a=float(i)*2.39996,r=sqrt((float(i)+.5)/12.)*uQ*4.2;s+=texture(uD,vec3(p.xy+vec2(cos(a),sin(a))*r,p.z-.0007));}return s/12.;}
float h1(float n){return fract(sin(n*127.1)*43758.5453);}
float n1(float x){float i=floor(x),f=fract(x);f=f*f*(3.-2.*f);return mix(h1(i),h1(i+1.),f);}
void main(){vec3 N=normalize(vN),V=normalize(uE-vP);float fold=0.;{float dv=dot(N,V);if(uK>.5&&uK<1.5&&uX[0].w>.5){fold=smoothstep(.02,-.10,dv);N=normalize(mix(N,V+vec3(0.,.8,0.),fold));}else if(dv<-.2)N=-N;}vec3 base;float ao=1.,cav=0.,act=0.,line=0.,t=0.;
 float wet=0.;bool cutc=false,lk=uX[0].w>.5&&uK>.5,hid=lk&&uK<1.5&&uX[4].w>0.&&abs(vR.x)<.205&&vR.y>uX[3].w+.090&&vR.y<uX[4].w-.050||lk&&uK<1.5&&uX[9].w>.5&&uX[9].w<1.5&&vR.y<.258;
 if(uK>2.5){/* cloth and hair layers */
  float ax=abs(vR.x),y=vR.y;
  if(uSh<1.5){float hem=uX[3].w,ws=uX[4].w;if(ax>.240||y<hem-.016||y>ws+.012)discard;cutc=ax>.225||y<hem||y>ws;float fw2=fwidth(y);float pt=uX[9].y,wb=max(.040,uX[9].z),sz=abs(vR.z+.004),fz=fwidth(vR.z)+.0004,on=step(.5,uX[8].w),md=clamp((y-hem)/(ws-hem),0.,1.),ou=smoothstep(.075,.090,ax);vec3 c1=uX[3].rgb,c2=uX[4].rgb,c3=uX[11].rgb;base=c1;
   if(pt<.5){base=mix(base,c2,smoothstep(.031,.028,sz)*smoothstep(.105,.112,ax)*on);base=mix(base,c2,smoothstep(hem+.014+fw2,hem+.014-fw2,y)*on);}
   else if(pt<1.5){float w=.026+.050*(1.-md)*(1.-md);base=mix(base,c3,smoothstep(w+.0075+fz,w+.0075-fz,sz)*ou);base=mix(base,c2,smoothstep(w+fz,w-fz,sz)*ou);}
   else if(pt<2.5){base=vR.x>0.?c1:c3;base=mix(base,c2,smoothstep(.010+fz,.010-fz,sz)*ou);base=mix(base,c2,smoothstep(hem+.012+fw2,hem+.012-fw2,y));}
   else if(pt<3.5){float a=y-ax*.55+vR.z*.42,h0=mix(hem,ws,.40)-.045,fa=fwidth(a)+.0004;base=mix(base,c2,smoothstep(.030+fa,.030-fa,abs(a-h0)));base=mix(base,c3,smoothstep(.0085+fa,.0085-fa,abs(a-h0-.050)));}
   else if(pt<4.5){base=mix(base,c2,smoothstep(hem+.082+fw2,hem+.082-fw2,y));base=mix(base,c3,smoothstep(.0055+fw2,.0055-fw2,abs(y-hem-.096)));}
   else if(pt<5.5){float nz=no3(vec3(vR.x*46.,y*30.,vR.z*46.));base=mix(c3,c1,smoothstep(.10,.72,md+.22*(nz-.5)));}
   else if(pt<6.5){float w=.020;base=mix(base,c2,smoothstep(.0030+fz,.0030-fz,abs(sz-w))*ou);base=mix(base,c2,smoothstep(.0035+fw2,.0035-fw2,abs(y-hem-.014)));}
   else if(pt<7.5){float an=atan(vR.z,ax-.09),zg=abs(fract(an*5.1)-.5)*.030,yb=y-hem;base=mix(base,c2,smoothstep(.052+fw2,.052-fw2,yb)*smoothstep(.016-fw2,.016+fw2,yb-zg*.0));base=mix(base,c3,smoothstep(.0028+fw2,.0028-fw2,abs(yb-.026-zg)));base=mix(base,c3,smoothstep(.0035+fw2,.0035-fw2,yb));base=mix(base,c2,smoothstep(.016+fz,.016-fz,sz)*ou);}
   else{base=mix(base,c3,smoothstep(.040+fz,.040-fz,sz)*ou);base=mix(base,c2,smoothstep(.030+fz,.030-fz,sz)*ou);base=mix(base,c2,smoothstep(hem+.020+fw2,hem+.020-fw2,y));}
   {float w0=smoothstep(ws-wb-fw2,ws-wb+fw2,y);base=mix(base,c2,w0);if(wb>.05){float rw=abs(fract((ws-y)/wb*3.)-.5)*wb/3.;base=mix(base,mix(c2,c3,.60),w0*smoothstep(wb/6.-.0032-fw2*.5,wb/6.-.0014,rw)*smoothstep(.0050,.0020,fw2));}}
   float f=no3(vec3(vR.x*34.,y*9.,vR.z*34.))+.5*no3(vec3(vR.x*80.,y*22.,vR.z*80.));float fo=sin(atan(vR.z,ax-.09)*9.+y*22.+2.*no3(vR*18.));float ht=(f*.0040+fo*.0011*smoothstep(ws-.03,ws-.12,y))*smoothstep(ws-wb+.01,ws-wb-.06,y);if(y>ws-wb)ht=.0008*sin(atan(vR.z,vR.x)*96.)*smoothstep(.0017,.0008,fw2);
   vec3 dx=dFdx(vP),dy=dFdy(vP),r1=cross(dy,N),r2=cross(N,dx);float det=dot(dx,r1);vec3 g=sign(det)*(dFdx(ht)*r1+dFdy(ht)*r2);N=normalize(abs(det)*N-g);ao=mix(1.,vC.z,.35)*mix(.72,1.,smoothstep(.0,.05,ax+step(.84,y)));}
  else if(uSh<2.5){float s=scalp(vR),b=uX[2].x>.5?beard(vR):0.,st=uX[1].w;float fd=fad(vR),hs=hlen(vR)*s*mix(.08,1.,fd);float bl=(uX[2].x>2.5?.0150*(1.+uX[17].w):uX[2].x>1.5?.0060*(1.+uX[17].w*.5):.0)*b,hpx=length(fwidth(vR));bool isB=bl>hs;if(max(hs,bl)<.0012)discard;
   vec3 q=vR*vec3(620.);if(isB&&uX[2].x>1.5)q=vR*520.;if(st>3.5&&st<4.5&&!isB){q=vR*300.;q+=1.3*vec3(sin(uHl*7.+vR.y*260.),cos(uHl*7.+vR.x*260.),sin(uHl*5.+vR.z*230.));}if(st>4.5&&st<5.5&&!isB)q=vR*vec3(620.,150.,60.);if(st>7.5&&st<8.5&&!isB)q=vR*vec3(560.,150.,300.);if(st>8.5&&st<9.5&&!isB)q=vR*vec3(110.,260.,640.);if(st>9.5&&!isB)q=vR*vec3(660.,200.,110.);if(false)q=vR*vec3(500.,120.,260.);
   float far=smoothstep(.0009,.0034,hpx),edn=no3(vR*230.);float d=mix(no3(q)*.55+no3(q*.33)*.45,.54,far*.70),cl0=no3(q*.24);d+=(cl0-.5)*.22;float dens=isB?.30:.24;float ed=isB?b:scalp(vR-vec3(0.,.0095*edn,0.));if(d<dens+uHl*uHl*.46+(1.-ed)*.6+(isB?0.:(1.-fd)*.34))discard;
   base=uX[1].rgb*(.42+.75*uHl)*mix(.56+.42*no3(q*.45)+.50*cl0,1.,st<1.5&&!isB?.85:far*.6);ao=mix(.45,1.,uHl)*mix(.6,1.,vC.z);}
  else if(uSh>3.5){if(y>.284)discard;float z=vR.z,sy=y-z,lx=mix(.110,.104,smoothstep(.08,.30,y))+.013*smoothstep(.0,.09,z)*(1.-smoothstep(.06,.12,y)),lm=dot(uX[10].rgb,vec3(.33));base=uX[10].rgb;float lc=smoothstep(-.014,.004,z)*smoothstep(.0175,.0150,abs(ax-lx))*smoothstep(.100,.088,z)*step(.03,y);base=mix(base,base*.60+.03,lc);base=mix(base,lm>.4?vec3(.24):vec3(.86),lc*smoothstep(.20,.30,abs(fract(sy*44.)-.5)));base=mix(base,uX[4].rgb,smoothstep(.262,.266,y));base=mix(base,uX[4].rgb,smoothstep(-.050,-.054,z)*smoothstep(.02,.03,y)*(1.-smoothstep(.13,.14,y)));base=mix(base,lm>.4?vec3(.30,.31,.33):vec3(.80),smoothstep(.0155,.0125,y));ao=mix(1.,vC.z,.4);}
  else{float fw3=fwidth(y);if(uX[7].w<.5)discard;float sl=uX[7].w<1.5?.335:.30;if(y>1.44&&length(vec2(ax/.098,(vR.z+.012)/.088))<1.)discard;if(y<.98||y>1.56||ax>sl)discard;base=uX[7].rgb;if(ax<.18)base=mix(base,uX[4].rgb,smoothstep(.0+fw3,-fw3,abs(y-(1.33+ax*.35))-.010)*step(.5,uX[8].w));ao=vC.z;base*=1.+vC.y*.12;}
 }
 else if(uK>1.5){base=uB;ao=vC.x;}
 else if(uK>.5){act=clamp(vC.x,0.,1.);cav=vC.y;ao=vC.z;base=lk?skinc(vR,wet):uB;float gr=uX[9].w,clw=0.;if(lk&&gr>1.5){vec3 aq=vec3(abs(vR.x)-.178,vR.y-1.448,vR.z+.012);float sa=dot(aq.xy,vec2(.70711,-.70711)),ab=smoothstep(.0135,.0120,abs(sa-.158))*step(.22,abs(vR.x))*step(1.1,vR.y),ak=smoothstep(.090,.093,vR.y)*smoothstep(.172,.169,vR.y)*step(abs(vR.x),.2);clw=max(ab,ak);base=mix(base,ak>.5?uX[3].rgb*.9+.02:uX[4].rgb,clw);base=mix(base,uX[11].rgb,ab*smoothstep(.0035,.0025,abs(sa-.158)));base*=1.-.10*clw*step(.5,fract((ak>.5?vR.y*170.:sa*260.)));cav*=1.-clw;}
  /* muscle fibres: thin, uneven grooves that vanish before they get smaller than a pixel */
  float w=fwidth(vF),m=vC.w*smoothstep(.0045,.0012,w);if(lk){m*=.10+.25*uX[5].z;act*=uX[5].w;cav*=.55+.7*uX[5].z;ao=mix(1.,ao,mix(.55,.92,smoothstep(-.05,.01,vR.z)));}
  {float wob=vF+.0016*sin(vR.y*38.+vR.x*21.)+.0009*sin(vR.y*91.);float a=n1(wob*260.+11.),b=n1(wob*560.+3.)*smoothstep(.0022,.0008,w);line=(smoothstep(.52,.98,a)*.9+b*.45)*m;
   float ht=-line*.00044;if(lk){float pw=length(fwidth(vR)),pf=smoothstep(.0012,.0004,pw);ht-=.00022*pf*no3(vR*820.)+.00030*smoothstep(.0022,.0008,pw)*no3(vR*330.);}vec3 dx=dFdx(vP),dy=dFdy(vP),r1=cross(dy,N),r2=cross(N,dx);float det=dot(dx,r1);vec3 g=sign(det)*(dFdx(ht)*r1+dFdy(ht)*r2);N=normalize(abs(det)*N-g);}
  t=smoothstep(.04,.60,act);vec3 h=mix(uG,uH,smoothstep(.30,.92,act));base=mix(base,h,t);base*=1.+cav*mix(.30,.38,t)-line*mix(.045,.105,t);}
 else base=vC.rgb;
 float nl=dot(N,uL),S=max(sh(),fold*.8*smoothstep(.35,.85,vC.z));float wr=max((nl+.35)/1.35,0.),key=wr*wr*.55+wr*.45;key*=mix(.42,1.,S*smoothstep(-.15,.15,nl));
 vec3 L2=normalize(vec3(-uL.z*.9-.2,.2,uL.x*.9));float f2=max((dot(N,L2)+.2)/1.2,0.),hemi=.5+.5*N.y;
 vec3 amb=mix(vec3(.56,.60,.60),vec3(.96,.985,.98),hemi)*mix(vec3(.20,.235,.225),vec3(1),ao);
 float ndv=max(dot(N,V),0.),fr=pow(1.-ndv,3.);vec3 H=normalize(uL+V);float sp=pow(max(dot(N,H),0.),uK>.5?18.:34.)*(uK>.5?.07:.09)*S;if(uX[0].w>.5&&uK>.5){float nh=max(dot(N,H),0.);sp=uK>2.5?(uSh>1.5&&uSh<2.5?pow(nh,22.)*.07:pow(nh,12.)*.045)*S:(pow(nh,26.)*.105+pow(nh,90.)*.10)*S*(1.+wet*2.);}
 vec3 col=base*(amb*.60+vec3(1.,.99,.965)*key*.60*mix(.62,1.,ao)+vec3(.86,.93,1.)*f2*.13*ao);
 col+=vec3(.93,.98,.97)*fr*.10*ao*(1.-act*.7)+sp;col=mix(col,col*1.34+base*.16,t);if(uX[0].w>.5&&uK>.5&&uK<2.5){float k=smoothstep(.45,.0,abs(nl-.02));col+=base*vec3(.20,.045,.02)*k*.55*(1.-t);}
 if(uN>.01){vec3 vh=normalize(vec3(V.x,.0001,V.z)),rt=vec3(vh.z,0.,-vh.x),L3=normalize(-vh*.72+rt*.62+vec3(0.,.50,0.)),L4=normalize(-vh*.80-rt*.60+vec3(0.,.38,0.));
  bool sk=uK>.5&&uK<2.5,cl=uK>2.5&&uSh<1.5,ha=uK>2.5&&uSh>1.5&&uSh<2.5,bo=uK>2.5&&uSh>3.5;
  float k1=max((nl+.14)/1.14,0.);k1*=mix(.30,1.,S*smoothstep(-.10,.14,nl));float tp=max(N.y*.6+.4,0.),ed=pow(1.-ndv,2.1),b3=smoothstep(-.05,.75,dot(N,L3)),b4=smoothstep(-.05,.75,dot(N,L4));
  vec3 li=vec3(1.,.965,.905)*k1*1.36+vec3(.80,.90,1.)*tp*tp*.32*ao+vec3(.62,.58,.52)*max(.30-N.y*.70,0.)*.17*ao+vec3(.36,.42,.54)*.17*ao+vec3(1.,.93,.85)*.27*mix(.55,1.,ao)*ndv;
  li+=(vec3(.70,.85,1.)*b3*1.20+vec3(1.,.84,.70)*b4*.72)*(.14+.86*ed)*mix(.6,1.,ao);
  vec3 c2=base*li,H3=normalize(L3+V),H4=normalize(L4+V);float nh=max(dot(N,H),0.),n3=max(dot(N,H3),0.),n4=max(dot(N,H4),0.);
  if(sk){float dry=0.;
   float gl=1.,q1=pow(nh,78.),q3=pow(n3,70.);if(q1+q3>.004){float wn=no3(vR*38.)*.62+no3(vR*112.)*.38;gl=.62+.55*smoothstep(.36,.80,wn)+.9*smoothstep(.70,.86,no3(vR*310.));}
   if(uK<1.5&&lk){float gg=uX[9].w;if(gg>1.5){dry=clamp(step(.090,vR.y)*step(vR.y,.172)*step(abs(vR.x),.2),0.,1.);}}
   c2+=base*vec3(.26,.055,.020)*smoothstep(.40,.0,abs(nl-.03))*.36*S;
   vec3 sp2=vec3(1.,.97,.93)*(pow(nh,17.)*.135+q1*.23*gl)*k1+vec3(.72,.87,1.)*(pow(n3,20.)*.20+q3*.15*gl)+vec3(1.,.86,.72)*pow(n4,24.)*.13;c2+=sp2*(1.-dry)*mix(.4,1.,ao)*(lk&&uK<1.5?1.-.85*exp(-pow((vR.y-1.577)/.021,2.))*step(vR.z,.0):1.);c2+=wet*pow(nh,60.)*.8;}
  else if(cl){float sat=uX[9].y>6.5?1.:.35;c2+=mix(base,vec3(1.),.35)*(pow(nh,9.)*.20*k1+pow(n3,8.)*.18+pow(n4,10.)*.10)*sat+vec3(.72,.87,1.)*ed*b3*.05;}
  else if(ha){c2+=vec3(.72,.85,1.)*b3*(.03+.16*ed)+vec3(1.,.95,.88)*pow(nh,16.)*.07*k1;}
  else{float lt=bo?.7:1.;c2+=(vec3(1.,.97,.93)*(pow(nh,24.)*.16+pow(nh,90.)*.26)*k1+vec3(.72,.87,1.)*pow(n3,22.)*.18)*lt;}
  col=mix(col,c2,uN);}
 col=1.-exp(-col*1.74);col=pow(clamp(col*1.115,0.,1.),vec3(.96));o=vec4(col*uF,uF);if(hid||cutc)discard;}`;
var VB0=`#version 300 es
precision highp float;precision highp int;
layout(location=0)in vec3 aP;layout(location=1)in vec4 aN;layout(location=2)in uvec4 aI;layout(location=3)in uvec4 aJ;layout(location=4)in vec4 aW;layout(location=5)in vec4 aX;layout(location=6)in uvec4 aL;layout(location=7)in vec4 aM;layout(location=8)in float aF;layout(location=9)in vec2 aO;
uniform sampler2D uT;uniform mat4 uV;uniform mat4 uS;uniform float uA[24];
out vec3 vP;out vec3 vN;out vec4 vC;out vec4 vS;out vec3 vR;out float vF;
void m(uint i,float w,inout vec4 a,inout vec4 b,inout vec4 c){int k=int(i)*3;a+=w*texelFetch(uT,ivec2(k,0),0);b+=w*texelFetch(uT,ivec2(k+1,0),0);c+=w*texelFetch(uT,ivec2(k+2,0),0);}
void main(){vec4 a=vec4(0),b=vec4(0),c=vec4(0);m(aI.x,aW.x,a,b,c);m(aI.y,aW.y,a,b,c);m(aI.z,aW.z,a,b,c);m(aI.w,aW.w,a,b,c);
 if(aX.x>0.){m(aJ.x,aX.x,a,b,c);m(aJ.y,aX.y,a,b,c);}if(aX.z>0.){m(aJ.z,aX.z,a,b,c);m(aJ.w,aX.w,a,b,c);}
 float s=1./dot(aW+aX,vec4(1));vec4 p=vec4(aP,1);vec3 q=vec3(dot(a,p),dot(b,p),dot(c,p))*s;vec3 x=vec3(a.x,b.x,c.x),y=vec3(a.y,b.y,c.y),z=vec3(a.z,b.z,c.z);vec3 n=aN.xyz;
 vN=normalize(cross(y,z)*n.x+cross(z,x)*n.y+cross(x,y)*n.z);vP=q;vR=aP;
 float g=uA[int(aL.x)]*aM.x+uA[int(aL.y)]*aM.y+uA[int(aL.z)]*aM.z+uA[int(aL.w)]*aM.w;
 vC=vec4(g,aN.w,aO.y,aO.x);vF=aF*1e-5;vS=uS*vec4(q+vN*.009,1);gl_Position=uV*vec4(q,1);}`;
var FS0=`#version 300 es
precision highp float;precision highp sampler2DShadow;
in vec3 vP;in vec3 vN;in vec4 vC;in vec4 vS;in vec3 vR;in float vF;
uniform sampler2DShadow uD;uniform vec3 uE;uniform vec3 uL;uniform float uK;uniform float uQ;uniform vec3 uB;uniform vec3 uH;uniform vec3 uG;uniform float uF;out vec4 o;
float sh(){vec3 p=vS.xyz/vS.w*.5+.5;if(p.x<0.||p.x>1.||p.y<0.||p.y>1.)return 1.;float s=0.;for(int i=0;i<12;i++){float a=float(i)*2.39996,r=sqrt((float(i)+.5)/12.)*uQ*4.2;s+=texture(uD,vec3(p.xy+vec2(cos(a),sin(a))*r,p.z-.0007));}return s/12.;}
float h1(float n){return fract(sin(n*127.1)*43758.5453);}
float n1(float x){float i=floor(x),f=fract(x);f=f*f*(3.-2.*f);return mix(h1(i),h1(i+1.),f);}
void main(){vec3 N=normalize(vN),V=normalize(uE-vP);if(dot(N,V)<-.2)N=-N;vec3 base;float ao=1.,cav=0.,act=0.,line=0.,t=0.;
 if(uK>1.5){base=uB;ao=vC.x;}
 else if(uK>.5){act=clamp(vC.x,0.,1.);cav=vC.y;ao=vC.z;base=uB;
  /* muscle fibres: thin, uneven grooves that vanish before they get smaller than a pixel */
  float w=fwidth(vF),m=vC.w*smoothstep(.0045,.0012,w);
  {float wob=vF+.0016*sin(vR.y*38.+vR.x*21.)+.0009*sin(vR.y*91.);float a=n1(wob*260.+11.),b=n1(wob*560.+3.)*smoothstep(.0022,.0008,w);line=(smoothstep(.52,.98,a)*.9+b*.45)*m;
   float ht=-line*.00044;vec3 dx=dFdx(vP),dy=dFdy(vP),r1=cross(dy,N),r2=cross(N,dx);float det=dot(dx,r1);vec3 g=sign(det)*(dFdx(ht)*r1+dFdy(ht)*r2);N=normalize(abs(det)*N-g);}
  t=smoothstep(.04,.60,act);vec3 h=mix(uG,uH,smoothstep(.30,.92,act));base=mix(base,h,t);base*=1.+cav*mix(.30,.38,t)-line*mix(.045,.105,t);}
 else base=vC.rgb;
 float nl=dot(N,uL),S=sh();float wr=max((nl+.35)/1.35,0.),key=wr*wr*.55+wr*.45;key*=mix(.42,1.,S*smoothstep(-.15,.15,nl));
 vec3 L2=normalize(vec3(-uL.z*.9-.2,.2,uL.x*.9));float f2=max((dot(N,L2)+.2)/1.2,0.),hemi=.5+.5*N.y;
 vec3 amb=mix(vec3(.56,.60,.60),vec3(.96,.985,.98),hemi)*mix(vec3(.20,.235,.225),vec3(1),ao);
 float ndv=max(dot(N,V),0.),fr=pow(1.-ndv,3.);vec3 H=normalize(uL+V);float sp=pow(max(dot(N,H),0.),uK>.5?18.:34.)*(uK>.5?.07:.09)*S;
 vec3 col=base*(amb*.60+vec3(1.,.99,.965)*key*.60*mix(.62,1.,ao)+vec3(.86,.93,1.)*f2*.13*ao);
 col+=vec3(.93,.98,.97)*fr*.10*ao*(1.-act*.7)+sp;col=mix(col,col*1.34+base*.16,t);
 col=1.-exp(-col*1.74);col=pow(clamp(col*1.115,0.,1.),vec3(.96));o=vec4(col*uF,uF);}`;
var NOLK=0;var VG='#version 300 es\nprecision highp float;layout(location=0)in vec2 aP;uniform mat4 uV;uniform mat4 uS;uniform vec4 uC;out vec4 vS;out vec2 vU;void main(){vec3 p=vec3(uC.x+aP.x*uC.w,uC.y,uC.z+aP.y*uC.w);vU=aP;vS=uS*vec4(p,1);gl_Position=uV*vec4(p,1);}';
var FG='#version 300 es\nprecision highp float;precision highp sampler2DShadow;in vec4 vS;in vec2 vU;uniform sampler2DShadow uD;uniform float uQ;uniform float uZ;out vec4 o;void main(){vec3 p=vS.xyz/vS.w*.5+.5;float s=0.,n=0.;for(int i=0;i<28;i++){float a=float(i)*2.39996,r=sqrt(float(i)+.5)*4.6*uQ;s+=texture(uD,vec3(p.xy+vec2(cos(a),sin(a))*r,p.z-.001));n+=1.;}s=1.-s/n;float d=length(vU);float a=s*.115*uZ*smoothstep(1.,.40,d);o=vec4(vec3(.05,.09,.08)*a,a);}';
var FD='#version 300 es\nprecision highp float;in vec3 vP;out vec4 o;void main(){o=vec4(1);}';
function prog(vs,fs,un){var p=gl.createProgram();[[vs,gl.VERTEX_SHADER],[fs,gl.FRAGMENT_SHADER]].forEach(function(x){var s=gl.createShader(x[1]);gl.shaderSource(s,x[0]);gl.compileShader(s);if(!gl.getShaderParameter(s,gl.COMPILE_STATUS))throw new Error("shader "+gl.getShaderInfoLog(s));gl.attachShader(p,s)});gl.linkProgram(p);if(!gl.getProgramParameter(p,gl.LINK_STATUS))throw new Error("link "+gl.getProgramInfoLog(p));var o={p:p};un.forEach(function(u){o[u]=gl.getUniformLocation(p,u)});return o}
var smap=null,smaps=[],SM=1536,GEN=0;
function initGL(){cv=document.createElement("canvas");cv.width=cv.height=16;gl=cv.getContext("webgl2",{alpha:true,antialias:true,premultipliedAlpha:true,preserveDrawingBuffer:false,powerPreference:"high-performance"});if(!gl)throw new Error("no webgl2");
 cv.addEventListener("webglcontextlost",function(e){e.preventDefault();ready=false});cv.addEventListener("webglcontextrestored",function(){try{MESH={};GEN++;glRes();ready=true;views.forEach(function(w){w.dirty=1});kick()}catch(x){failed=true}});glRes()}
function mkShadow(n){var m={t:gl.createTexture(),f:gl.createFramebuffer(),n:n};gl.bindTexture(gl.TEXTURE_2D,m.t);gl.texImage2D(gl.TEXTURE_2D,0,gl.DEPTH_COMPONENT24,n,n,0,gl.DEPTH_COMPONENT,gl.UNSIGNED_INT,null);[[gl.TEXTURE_MIN_FILTER,gl.LINEAR],[gl.TEXTURE_MAG_FILTER,gl.LINEAR],[gl.TEXTURE_WRAP_S,gl.CLAMP_TO_EDGE],[gl.TEXTURE_WRAP_T,gl.CLAMP_TO_EDGE],[gl.TEXTURE_COMPARE_MODE,gl.COMPARE_REF_TO_TEXTURE],[gl.TEXTURE_COMPARE_FUNC,gl.LEQUAL]].forEach(function(x){gl.texParameteri(gl.TEXTURE_2D,x[0],x[1])});
 gl.bindFramebuffer(gl.FRAMEBUFFER,m.f);gl.framebufferTexture2D(gl.FRAMEBUFFER,gl.DEPTH_ATTACHMENT,gl.TEXTURE_2D,m.t,0);gl.drawBuffers([gl.NONE]);gl.readBuffer(gl.NONE);gl.bindFramebuffer(gl.FRAMEBUFFER,null);return m}
function glRes(){var u=["uT","uV","uS","uA","uD","uE","uL","uK","uQ","uB","uH","uG","uF","uM","uC","uZ","uX","uSh","uHl","uN"];try{PR.body=prog(VB,FS,u);PR.eq=prog(VE,FS,u)}catch(e){NOLK=1;PR.body=prog(VB0,FS0,u);PR.eq=prog(VE,FS0,u)}PR.gr=prog(VG,FG,u);PR.bodyD=prog(NOLK?VB0:VB,FD,u);PR.eqD=prog(VE,FD,u);
 tex=gl.createTexture();gl.bindTexture(gl.TEXTURE_2D,tex);var n=B.prims.length*3;texData=new Float32Array(n*4);gl.texImage2D(gl.TEXTURE_2D,0,gl.RGBA32F,n,1,0,gl.RGBA,gl.FLOAT,texData);gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MIN_FILTER,gl.NEAREST);gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MAG_FILTER,gl.NEAREST);gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_S,gl.CLAMP_TO_EDGE);gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_T,gl.CLAMP_TO_EDGE);
 smaps=[mkShadow(1536),mkShadow(704)];
 /* body VAO */
 var S=44,vb=gl.createBuffer(),ib=gl.createBuffer();MESH.body={vao:gl.createVertexArray(),n:BM.nt};if(!BM.hd){var hd=[],cl0=[],tp=[],bt=[],F=BM.f,Tt=BM.tri;for(var hi=0;hi<Tt.length;hi+=3){var y0=9,y1=-9,xx=0;for(var hj=0;hj<3;hj++){var ho=Tt[hi+hj]*11;y0=Math.min(y0,F[ho+1]);y1=Math.max(y1,F[ho+1]);xx=Math.max(xx,Math.abs(F[ho]))}if(y0>1.545&&xx<.13)hd.push(Tt[hi],Tt[hi+1],Tt[hi+2]);if(y1>.44&&y0<1.12&&xx<.235)cl0.push(Tt[hi],Tt[hi+1],Tt[hi+2]);if(y1>.97&&y0<1.57&&xx<.37)tp.push(Tt[hi],Tt[hi+1],Tt[hi+2]);if(y0<.30&&xx<.25)bt.push(Tt[hi],Tt[hi+1],Tt[hi+2])}BM.bt=new Uint16Array(bt);BM.hd=new Uint16Array(hd);BM.cl=new Uint16Array(cl0);BM.tp=new Uint16Array(tp)}gl.bindVertexArray(MESH.body.vao);gl.bindBuffer(gl.ARRAY_BUFFER,vb);gl.bufferData(gl.ARRAY_BUFFER,BM.buf,gl.STATIC_DRAW);
 gl.enableVertexAttribArray(0);gl.vertexAttribPointer(0,3,gl.FLOAT,false,S,0);gl.enableVertexAttribArray(1);gl.vertexAttribPointer(1,4,gl.BYTE,true,S,12);gl.enableVertexAttribArray(2);gl.vertexAttribIPointer(2,4,gl.UNSIGNED_BYTE,S,16);gl.enableVertexAttribArray(3);gl.vertexAttribIPointer(3,4,gl.UNSIGNED_BYTE,S,20);gl.enableVertexAttribArray(4);gl.vertexAttribPointer(4,4,gl.UNSIGNED_BYTE,true,S,24);gl.enableVertexAttribArray(5);gl.vertexAttribPointer(5,4,gl.UNSIGNED_BYTE,true,S,28);gl.enableVertexAttribArray(6);gl.vertexAttribIPointer(6,4,gl.UNSIGNED_BYTE,S,32);gl.enableVertexAttribArray(7);gl.vertexAttribPointer(7,4,gl.UNSIGNED_BYTE,true,S,36);gl.enableVertexAttribArray(8);gl.vertexAttribPointer(8,1,gl.SHORT,false,S,40);gl.enableVertexAttribArray(9);gl.vertexAttribPointer(9,2,gl.UNSIGNED_BYTE,true,S,42);MESH.body.ib=ib;gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER,ib);gl.bufferData(gl.ELEMENT_ARRAY_BUFFER,BM.tri,gl.STATIC_DRAW);gl.bindVertexArray(null);
 /* hands: left as stored, right mirrored */
 for(var h in B.hand){var H=B.hand[h],n2=H.p.length/3;["L","R"].forEach(function(s){var g=new Float32Array(n2*9),sg=s==="L"?1:-1;for(var i=0;i<n2;i++){g[i*9]=H.p[i*3]/1e5*sg;g[i*9+1]=H.p[i*3+1]/1e5;g[i*9+2]=H.p[i*3+2]/1e5;g[i*9+3]=(H.q[i*4]<<24>>24)/127*sg;g[i*9+4]=(H.q[i*4+1]<<24>>24)/127;g[i*9+5]=(H.q[i*4+2]<<24>>24)/127;var a=H.q[i*4+3]/255;a=.35+.65*a;g[i*9+6]=a;g[i*9+7]=a;g[i*9+8]=a}
   var t=new Uint16Array(H.t.length);for(i=0;i<t.length;i+=3){t[i]=H.t[i];t[i+1]=H.t[i+(sg>0?1:2)];t[i+2]=H.t[i+(sg>0?2:1)]}MESH["hand_"+h+s]=upl(g,t)})}
 /* ground */
 var q=gl.createBuffer();MESH.gr={vao:gl.createVertexArray()};gl.bindVertexArray(MESH.gr.vao);gl.bindBuffer(gl.ARRAY_BUFFER,q);gl.bufferData(gl.ARRAY_BUFFER,new Float32Array([-1,-1,1,-1,-1,1,1,1]),gl.STATIC_DRAW);gl.enableVertexAttribArray(0);gl.vertexAttribPointer(0,2,gl.FLOAT,false,0,0);gl.bindVertexArray(null);
 for(var k in LIBG)MESH[k]=null}
function upl(f,t){var m={vao:gl.createVertexArray(),n:t.length,ty:t instanceof Uint32Array?gl.UNSIGNED_INT:gl.UNSIGNED_SHORT},b=gl.createBuffer(),i=gl.createBuffer();gl.bindVertexArray(m.vao);gl.bindBuffer(gl.ARRAY_BUFFER,b);gl.bufferData(gl.ARRAY_BUFFER,f,gl.STATIC_DRAW);[0,1,2].forEach(function(k){gl.enableVertexAttribArray(k);gl.vertexAttribPointer(k,3,gl.FLOAT,false,36,k*12)});gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER,i);gl.bufferData(gl.ELEMENT_ARRAY_BUFFER,t,gl.STATIC_DRAW);gl.bindVertexArray(null);m.del=function(){gl.deleteVertexArray(m.vao);gl.deleteBuffer(b);gl.deleteBuffer(i)};return m}
function geoUp(g){return upl(new Float32Array(g.v),g.v.length/9>65535?new Uint32Array(g.i):new Uint16Array(g.i))}
/* shared parts that move: built once, on first use */
var LIBG={};
function part(name,fn){LIBG[name]=fn}
function mesh(name){if(!MESH[name]){var g=new Geo();LIBG[name](g);MESH[name]=geoUp(g)}return MESH[name]}

/* ---------- camera ---------- */
function persp(f,a,n,r){var t=1/Math.tan(f*R/2);return [t/a,0,0,0,0,t,0,0,0,0,(r+n)/(n-r),-1,0,0,2*r*n/(n-r),0]}
function ortho(w,n,f){return [1/w,0,0,0,0,1/w,0,0,0,0,-2/(f-n),0,0,0,-(f+n)/(f-n),1]}
function look(e,c,u){var z=nrm(sub(e,c)),x=nrm(crs(u,z)),y=crs(z,x);return [x[0],y[0],z[0],0,x[1],y[1],z[1],0,x[2],y[2],z[2],0,-dot(x,e),-dot(y,e),-dot(z,e),1]}
function m44(a,b){var o=new Array(16);for(var c=0;c<4;c++)for(var r=0;r<4;r++)o[c*4+r]=a[r]*b[c*4]+a[4+r]*b[c*4+1]+a[8+r]*b[c*4+2]+a[12+r]*b[c*4+3];return o}

/* ---------- recipes ---------- */
function mix(a,b,t){if(typeof a==="number"&&typeof b==="number")return a+(b-a)*t;if(Array.isArray(a)&&Array.isArray(b)){var o=[];for(var i=0;i<a.length;i++)o.push(mix(a[i],b[i],t));return o}if(a&&b&&typeof a==="object"&&typeof b==="object"){var q={};for(var k in a)q[k]=k in b?mix(a[k],b[k],t):a[k];for(k in b)if(!(k in a))q[k]=b[k];return q}return t<.5?a:b}
var ease=function(x){return x*x*(3-2*x)};
/* phase of a rep: 0 at start, 1 at the top. Lowering is slower than lifting. */
function rep(u,t){t=t||[.40,.10,.36,.14];var a=t[0],b=a+t[1],c=b+t[2];if(u<a)return ease(u/a);if(u<b)return 1;if(u<c)return 1-ease((u-b)/t[2]);return 0}
/* how far a held weight reaches from its handle, so plates stay inside the picture */
var PRAD={};function partR(k){if(PRAD[k]!=null)return PRAD[k];if(!/^(bar|barM|barS|ez|trap|db|dbB|kb|hplate|wheel|mball|swiss)$/.test(k)||!LIBG[k])return PRAD[k]=0;var g=new Geo(),m=0;LIBG[k](g);for(var i=0;i<g.v.length;i+=9)m=Math.max(m,Math.hypot(g.v[i+1],g.v[i+2]));return PRAD[k]=Math.max(0,m-.05)}
/* Key poses may describe an arm by joint angles, by a point on the chest or by a point in the room. Those can not be blended, so bring them all to the room first. */
function sameSpace(rc){if(rc._ks)return rc.keys;rc._ks=1;var K=rc.keys,S=null,kind=function(h,leg){return !h?"-":h.ang?"ang":leg?(h.a?"a":"p"):(h.s?"s":"g")+(h.flat?"f":"")+(h.dir?"d":"")},sol=function(){return S||(S=K.map(function(k){return solve(k[1])}))},out=K.map(function(k){var q={};for(var i in k[1])q[i]=k[1][i];return [k[0],q]}),ch=0,nm={};K.forEach(function(k){for(var i in k[1])if(typeof k[1][i]==="number")nm[i]=1});out.forEach(function(k){for(var i in nm)if(k[1][i]==null){k[1][i]=0;ch=1}});K=out;out=K.map(function(k){var q={};for(var i in k[1])q[i]=k[1][i];return [k[0],q]});
 ["L","R"].forEach(function(z){var hk={},lk={};K.forEach(function(k){hk[kind(k[1]["h"+z])]=1;lk[kind(k[1]["f"+z],1)]=1});
  if(Object.keys(hk).length>1||hk.s||hk.sd){ch=1;sol().forEach(function(Q,i){var h=Q.hands[z],a=Q.J["sh"+z],e=Q.J["el"+z],w=Q.J["wr"+z],o=K[i][1]["h"+z]||{};out[i][1]["h"+z]={g:h.g.slice(),dir:h.y.slice(),th:h.t.slice(),pole:nrm(sub(e,lerp(a,w,.53))),k:h.k};if(o.shr!=null)out[i][1]["h"+z].shr=o.shr})}
  if(Object.keys(lk).length>1){ch=1;sol().forEach(function(Q,i){var h=Q.J["hip"+z],n=Q.J["kn"+z],a=Q.J["an"+z],F=Q.M[BN["foot"+z]];out[i][1]["f"+z]={a:a.slice(),up:md(F,[0,1,0]),fw:md(F,[0,0,1]),pole:nrm(sub(n,lerp(h,a,.51))),heel:0}})}});
 if(ch)rc.keys=out;return rc.keys}
function poseAt(rc,u){if(rc.path)return rc.path(u);if(rc.keys){var K=sameSpace(rc),n=K.length;for(var i=0;i<n;i++){var a=K[i],b=K[(i+1)%n],t1=i===n-1?1:b[0];if(u>=a[0]&&u<=t1){var X=mix(a[1],b[1],ease((u-a[0])/Math.max(1e-6,t1-a[0])));["fL","fR"].forEach(function(f){if(X[f]&&X[f].a&&X[f].a[1]<.075)X[f].a[1]=.075});return X}}return K[0][1]}var s=rep(u,rc.tempo);return rc.pose?rc.pose(s,u):mix(rc.A,rc.B,s)}
function prep(rc){if(rc._r)return rc;rc._r=1;rc.dur=rc.dur||3.4;var g=new Geo();if(rc.eq)rc.eq(g);rc._g=g;
 /* fit: sample joints and parts across the rep */
 var pts=[],NF=rc.path?40:14;for(var i=0;i<=NF;i++){var P=poseAt(rc,i/NF*.99),S=solve(P);for(var k in S.J){pts.push(S.J[k])}if(P.two&&rc.fit2!==0){var S9=solve(P.two);for(k in S9.J)pts.push(S9.J[k])}pts.push(mad(S.J.toL,sub(S.J.toL,S.J.anL),.55),mad(S.J.toR,sub(S.J.toR,S.J.anR),.55));pts.push(S.hands.L.g,S.hands.R.g);if(rc.dyn){rc.dyn(P,S).forEach(function(d){if(d.fit!==0){var f0=d.fp||[[d.m[3],d.m[7],d.m[11]]],R0=partR(d.k);f0.forEach(function(q){pts.push(q);if(R0)for(var a=0;a<8;a++){var ca=Math.cos(a*Math.PI/4)*R0,sa=Math.sin(a*Math.PI/4)*R0;pts.push([q[0]+d.m[1]*ca+d.m[2]*sa,q[1]+d.m[5]*ca+d.m[6]*sa,q[2]+d.m[9]*ca+d.m[10]*sa])}})}})}}
 (rc.fit||[]).forEach(function(q){pts.push(q)});if(g.v.length&&rc.fitEq!==0){var lo=[9,9,9],hi=[-9,-9,-9];for(i=0;i<g.v.length;i+=9)for(k=0;k<3;k++){lo[k]=Math.min(lo[k],g.v[i+k]);hi[k]=Math.max(hi[k],g.v[i+k])}for(i=0;i<8;i++)pts.push([i&1?hi[0]:lo[0],i&2?hi[1]:lo[1],i&4?hi[2]:lo[2]])}
 rc._pts=pts;return rc}
/* which half of the rep is the lift? Follow the load: weight stack, cable length, held weight, or the body itself */
function loadAt(rc,u){var P=poseAt(rc,u),S=solve(P),d=rc.dyn?rc.dyn(P,S):[],a={},k,J=S.J;d.forEach(function(x){k=x.k==="stk"?"a":/^(cable|band)$/.test(x.k)?"b":/^(bar|barM|barS|bar0|ez|trap|db|dbB|kb|hplate|mball|sandbag|platf|hackpad|sbar)$/.test(x.k)?"c":"";if(!k)return;var v=k==="b"?Math.hypot(x.m[1],x.m[5],x.m[9]):x.m[7];a[k]=a[k]||[];a[k].push(v)});var o={};for(k in a)o[k]=a[k].reduce(function(p,q){return p+q},0)/a[k].length;o.d=(J.pelvis[1]*2+J.chest[1]*3+J.head[1]+J.knL[1]+J.knR[1]+J.anL[1]*.5+J.anR[1]*.5+J.wrL[1]*.4+J.wrR[1]*.4)/9.8;return o}
function phase(rc,u){prep(rc);if(rc.path||rc.keys||rc.hold)return "";var t=rc.tempo||[.40,.10,.36,.14];var F=rc.fam||"",K=rc.key||"";if(rc._dir==null){if(/"alt":1/.test(K)||F==="twist"||(F==="dip"&&/"(mach|plate)":1/.test(K)))rc._dir=0;else if(/^(abduct|crunch|mrow|mpress|pullup|pecdeck|curl|raise|pushdown|ohext|shrug|kickback|tib|neck|crow|csrow)$/.test(F)||(F==="pullover"&&/"mach":1/.test(K))||(F==="legcurl"&&!/nord/.test(K)))rc._dir=1;else if(F==="squat")rc._dir=-1;rc._soft=/"eq":"(cable|band|mach|plate)"|"(mach|cable|band)":1/.test(K)||/^(mpress|mrow|crow|cfly|pecdeck|pulldown|pushdown|facepull|sapd|legext|legcurl|legpress)$/.test(F)}if(rc._dir==null){var A=loadAt(rc,0),B1=loadAt(rc,t[0]+t[1]/2),d=0;["a","b","c","d"].some(function(k){if(A[k]==null||B1[k]==null)return false;var e=B1[k]-A[k];if(Math.abs(e)<(k==="d"?.035:.045))return false;d=e>0?1:-1;return true});rc._dir=d}
 if(!rc._dir||(t[0]>.44&&t[1]<.06))return "";var up=rc._dir>0;if(u<t[0]*.97)return up?"lift":"lower";if(u<t[0]+t[1])return up?"top":"bottom";if(u<t[0]+t[1]+t[2]*.97)return up?"lower":"lift";return up?"bottom":"top"}
function camFor(rc,yaw,pitch,asp,zoom,at,dist,fk,pad,fv){var fov=fv||24,pts=rc._pts,cy=Math.cos(yaw),sy=Math.sin(yaw),cp=Math.cos(pitch),sp=Math.sin(pitch),z=[sy*cp,sp,cy*cp],x=[cy,0,-sy],y=crs(z,x),lx=1e9,hx=-1e9,ly=1e9,hy=-1e9,i,p,a,b;
 for(i=0;i<pts.length;i++){p=pts[i];a=dot(p,x);b=dot(p,y);if(a<lx)lx=a;if(a>hx)hx=a;if(b<ly)ly=b;if(b>hy)hy=b}
 var cx=(lx+hx)/2,cyy=(ly+hy)/2,c=add(mul(x,cx),mul(y,cyy)),t=Math.tan(fov*R/2),D=0,m=.085,cz=0,pt=pad?pad[0]:0,pb=pad?pad[1]:0,tv=t*(1-pt-pb);for(i=0;i<pts.length;i++)cz+=dot(pts[i],z);cz/=pts.length;c=mad(c,z,cz);
 for(i=0;i<pts.length;i++){p=sub(pts[i],c);D=Math.max(D,dot(p,z)+(Math.abs(dot(p,x))+m)/(t*asp),dot(p,z)+(Math.abs(dot(p,y))+m)/tv)}
 D*=(rc.zoom||1)/(zoom||1);if(pt||pb)c=mad(c,y,-(pb-pt)*t*D);if(at){c=lerp(c,at,fk==null?1:fk);D+=((dist||D)-D)*(fk==null?1:fk)}var e=mad(c,z,D);return {e:e,m:m44(persp(fov,asp,.08,20),look(e,c,[0,1,0])),c:c,D:D}}
var LD=null,POST=null,NIGHT=null,texB=null,texDB=null,HL=[1.0,.150,.055],HG=[1.0,.36,.19],BASE=[.745,.812,.787];
function draw(rc,u,o){prep(rc);var W=o.w,H=o.h;smap=smaps[W<440?1:0];SM=smap.n;if(cv.width<W||cv.height<H){cv.width=Math.max(cv.width,W);cv.height=Math.max(cv.height,H)}
 if(!rc._m||rc._gen!==GEN){rc._m=rc._g.v.length?geoUp(rc._g):{none:1};rc._gen=GEN}
 var P=poseAt(rc,u);if(rc.cam){var KC=rc.cam(u,W/H);o=Object.assign({},o,{yaw:o.yaw+KC.yaw,pitch:Math.max(-.1,Math.min(1.3,o.pitch+KC.pitch)),at:KC.c,d:KC.D/(o.zoom||1),fov:KC.fov})}var Q=P.two||null,S2=null;if(o.br!=null)[P,Q].forEach(function(p,i){if(!p)return;var bq=Math.sin(o.br*1.9+i*1.7);p.sp=(p.sp||0)-.55*bq;p.shr=(p.shr||0)+.45*bq;p.nk=(p.nk||0)+.5*bq+.35*Math.sin(o.br*.63+i)});var S=solve(P);muscles(S,texData);var parts=rc.dyn?rc.dyn(P,S):[];if(Q){S2=solve(Q);if(!texB||texB.gen!==GEN){texB=gl.createTexture();texB.gen=GEN;texDB=new Float32Array(texData.length);gl.activeTexture(gl.TEXTURE0);gl.bindTexture(gl.TEXTURE_2D,texB);gl.texImage2D(gl.TEXTURE_2D,0,gl.RGBA32F,B.prims.length*3,1,0,gl.RGBA,gl.FLOAT,null);[[gl.TEXTURE_MIN_FILTER,gl.NEAREST],[gl.TEXTURE_MAG_FILTER,gl.NEAREST],[gl.TEXTURE_WRAP_S,gl.CLAMP_TO_EDGE],[gl.TEXTURE_WRAP_T,gl.CLAMP_TO_EDGE]].forEach(function(q){gl.texParameteri(gl.TEXTURE_2D,q[0],q[1])})}muscles(S2,texDB);gl.activeTexture(gl.TEXTURE0);gl.bindTexture(gl.TEXTURE_2D,texB);gl.texSubImage2D(gl.TEXTURE_2D,0,0,0,B.prims.length*3,1,gl.RGBA,gl.FLOAT,texDB);if(rc.dyn)parts=parts.concat((rc.dyn2||rc.dyn)(Q,S2,1))}
 gl.activeTexture(gl.TEXTURE0);gl.bindTexture(gl.TEXTURE_2D,tex);gl.texSubImage2D(gl.TEXTURE_2D,0,0,0,B.prims.length*3,1,gl.RGBA,gl.FLOAT,texData);
 var fq=o.fo?skin(o.fo.o,texData):null,cam=fq?camFor(rc,o.yaw,o.pitch,W/H,o.zoom,mad(fq.p,fq.n,-.05),o.fo.d,o.fo.k,o.pad):camFor(rc,o.yaw,o.pitch,W/H,o.zoom,o.at,o.d,null,o.pad,o.fov),lx=nrm(rc.light||[-.46,.74,.60]);/* light turns with the camera so the form always reads */
 LD={m:cam.m,a:S.J,b:S2?S2.J:null};if(NOLK){o.look=null;o.look2=null}var LX1=o.look?lookArr(o.look):LOFF,LX2=o.look2?lookArr(o.look2):LX1,LX=LX1,L0=o.look;
 var ca=Math.cos(o.yaw*.92),sa=Math.sin(o.yaw*.92),L=nrm([lx[0]*ca+lx[2]*sa,lx[1],-lx[0]*sa+lx[2]*ca]),rad=rc.rad||1.35,cc=[cam.c[0],Math.min(cam.c[1],.95),cam.c[2]],SV=m44(ortho(rad,.1,6),look(mad(cc,L,3),cc,Math.abs(L[1])>.97?[0,0,1]:[0,1,0])),EY=[1,0,0,0,0,1,0,0,0,0,1,0];
 function eqs(p,sh){gl.useProgram(p.p);gl.uniformMatrix4fv(p.uV,false,sh?SV:cam.m);if(!sh){common(p);gl.uniform1f(p.uK,0)}
  if(rc._m.vao){gl.uniform4fv(p.uM,EY);gl.bindVertexArray(rc._m.vao);gl.drawElements(gl.TRIANGLES,rc._m.n,rc._m.ty,0)}
  parts.forEach(function(d){if(sh&&d.nosh)return;var m=mesh(d.k);gl.uniform4fv(p.uM,d.m);gl.bindVertexArray(m.vao);gl.drawElements(gl.TRIANGLES,m.n,m.ty,0)})}
 function hands(p,sh,w){var LK=w?(o.look2||o.look):o.look,SS=w?S2:S;if(!sh){gl.uniform1f(p.uK,2);gl.uniform3fv(p.uB,LK?LK.skin:BASE)}["L","R"].forEach(function(s){var h=SS.hands[s],m=MESH["hand_"+h.k+s];gl.uniform4fv(p.uM,h.M);gl.bindVertexArray(m.vao);gl.drawElements(gl.TRIANGLES,m.n,m.ty,0)})}
 function common(p){gl.uniformMatrix4fv(p.uS,false,SV);gl.uniform1i(p.uD,1);gl.uniform3fv(p.uE,cam.e);gl.uniform3fv(p.uL,L);gl.uniform1f(p.uQ,1/SM);gl.uniform3fv(p.uB,BASE);gl.uniform3fv(p.uH,HL);gl.uniform3fv(p.uG,HG);gl.uniform1f(p.uF,1);gl.uniform1f(p.uN,o.nt||0)}
 function body(p,sh,w){if(!w&&P.hide)return;gl.useProgram(p.p);gl.activeTexture(gl.TEXTURE0);gl.bindTexture(gl.TEXTURE_2D,w?texB:tex);LX=w?LX2:LX1;gl.uniformMatrix4fv(p.uV,false,sh?SV:cam.m);gl.uniform1i(p.uT,0);gl.uniform1fv(p.uA,(!w&&o.act)||ZERO);gl.uniform4fv(p.uX,LX);gl.uniform1f(p.uSh,0);if(!sh){common(p);gl.uniform1f(p.uK,1);if(o.look)gl.uniform3fv(p.uH,HLS)}gl.bindVertexArray(MESH.body.vao);gl.drawElements(gl.TRIANGLES,MESH.body.n,gl.UNSIGNED_SHORT,0);
  if(o.look){if(!MESH.lk||MESH.lk.gen!==GEN){MESH.lk={gen:GEN};["hd","cl","tp","bt"].forEach(function(k){var b=gl.createBuffer();gl.bindVertexArray(null);gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER,b);gl.bufferData(gl.ELEMENT_ARRAY_BUFFER,BM[k],gl.STATIC_DRAW);MESH.lk[k]=b});gl.bindVertexArray(MESH.body.vao)}
   var lay=function(k){gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER,MESH.lk[k]);gl.drawElements(gl.TRIANGLES,BM[k].length,gl.UNSIGNED_SHORT,0)};if(!sh)gl.uniform1f(p.uK,3);
   if(LX[19]>0&&(!sh||1)){if(!sh){gl.uniform1f(p.uSh,1);lay("cl")}}
   if(!sh&&LX[31]>0){gl.uniform1f(p.uSh,3);lay("tp")}if(!sh&&LX[39]>.5&&LX[39]<1.5){gl.uniform1f(p.uSh,4);lay("bt")}
   if(!sh&&(LX[7]>.5||LX[8]>1.5)){var nL=W<230||tier>2?4:W<520||tier>1?8:14;gl.uniform1f(p.uSh,2);for(var li=1;li<=nL;li++){gl.uniform1f(p.uHl,li/nL);lay("hd")}}
   gl.uniform1f(p.uSh,0);gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER,MESH.body.ib)}}
 gl.enable(gl.DEPTH_TEST);gl.depthMask(true);gl.disable(gl.BLEND);gl.disable(gl.CULL_FACE);
 gl.activeTexture(gl.TEXTURE1);gl.bindTexture(gl.TEXTURE_2D,null);gl.activeTexture(gl.TEXTURE0);
 gl.bindFramebuffer(gl.FRAMEBUFFER,smap.f);gl.viewport(0,0,SM,SM);gl.clearDepth(1);gl.clear(gl.DEPTH_BUFFER_BIT);gl.enable(gl.POLYGON_OFFSET_FILL);gl.polygonOffset(1.5,2);body(PR.bodyD,1);if(Q)body(PR.bodyD,1,1);eqs(PR.eqD,1);if(!P.hide)hands(PR.eqD,1);if(Q)hands(PR.eqD,1,1);gl.disable(gl.POLYGON_OFFSET_FILL);gl.bindFramebuffer(gl.FRAMEBUFFER,null);
 gl.activeTexture(gl.TEXTURE1);gl.bindTexture(gl.TEXTURE_2D,smap.t);gl.activeTexture(gl.TEXTURE0);
 gl.enable(gl.SCISSOR_TEST);gl.scissor(0,cv.height-H,W,H);gl.viewport(0,cv.height-H,W,H);gl.clearColor(0,0,0,0);gl.clear(gl.COLOR_BUFFER_BIT|gl.DEPTH_BUFFER_BIT);
 body(PR.body,0);if(Q)body(PR.body,0,1);eqs(PR.eq,0);
 /* hands share the skin colour: vertex colour carries their shading */
 gl.useProgram(PR.eq.p);if(!P.hide)hands(PR.eq,0);if(Q)hands(PR.eq,0,1);
 var g=PR.gr;gl.useProgram(g.p);gl.enable(gl.BLEND);gl.blendFunc(gl.ONE,gl.ONE_MINUS_SRC_ALPHA);gl.depthMask(false);gl.uniformMatrix4fv(g.uV,false,cam.m);gl.uniformMatrix4fv(g.uS,false,SV);gl.uniform1i(g.uD,1);gl.uniform1f(g.uQ,1/SM);gl.uniform1f(g.uZ,o.dark?1.6:1);gl.uniform4f(g.uC,cc[0],rc.gy||0.001,cc[2],1.9);if(cam.e[1]>.02){gl.bindVertexArray(MESH.gr.vao);gl.drawArrays(gl.TRIANGLE_STRIP,0,4)}
 gl.depthMask(true);gl.disable(gl.BLEND);gl.disable(gl.SCISSOR_TEST);gl.bindVertexArray(null);return {S:S,cam:cam,S2:S2}}
var ZERO=new Float32Array(24),LOFF=new Float32Array(72),HLS=[.95,.10,.03];
/* a look: {skin,hair,style,line,beard,bk,brow,shorts,hem,trim,waist,bulk,belly,cut,mus,jaw,nose,wide,browb,top,tk,eye,flare} */
function lookArr(l){if(l._a)return l._a;var a=new Float32Array(72),n=function(v,d){return v==null?d:v};a.set(l.skin||[.62,.42,.31],0);a[3]=1;a.set(l.hair||[.06,.045,.04],4);a[7]=n(l.style,2);a[8]=n(l.beard,0);a[9]=n(l.line,0);a[10]=n(l.bk,0);a[11]=n(l.brow,0);a.set(l.shorts||[.05,.05,.06],12);a[15]=n(l.hem,.62);a.set(l.trim||[.7,.7,.7],16);a[19]=n(l.waist,1.035);a[20]=n(l.bulk,0);a[21]=n(l.belly,0);a[22]=n(l.cut,.5);a[23]=n(l.mus,0);a[24]=n(l.jaw,0);a[25]=n(l.nose,0);a[26]=n(l.wide,0);a[27]=n(l.browb,0);a.set(l.top||[.1,.1,.12],28);a[31]=n(l.tk,0);a.set(l.eye||[.20,.11,.06],32);a[35]=n(l.flare,1);a[36]=n(l.frame,0);a[37]=n(l.pat,0);a[38]=n(l.wb,0);a[39]=n(l.gear,0);a.set(l.boots||[.86,.86,.87],40);a.set(l.c3||l.trim||[.7,.7,.7],44);a[47]=n(l.fade,.030);if(l.hd)a.set(l.hd,48);if(l.bo)a.set(l.bo,64);Object.defineProperty(l,"_a",{value:a,enumerable:false,configurable:true});return a}
function actOf(pri,sec){var a=new Float32Array(24);(sec||[]).forEach(function(n){var i=B.labels.indexOf(n);if(i>0)a[i]=.50;if(n==="Chest")a[B.labels.indexOf("Upper Chest")]=.5});(pri||[]).forEach(function(n){var i=B.labels.indexOf(n);if(i>0)a[i]=1;if(n==="Chest"&&!a[B.labels.indexOf("Upper Chest")])a[B.labels.indexOf("Upper Chest")]=.85;if(n==="Upper Chest")a[B.labels.indexOf("Chest")]=Math.max(a[B.labels.indexOf("Chest")],.6)});return a}

/* ---------- live views ---------- */
var views=[],raf=0,last=0,tier=0,filt=null;
/* A slow phone gets fewer moving thumbnails and fewer pixels, never a frozen page. */
var DPR=[3,2,1.6,1.3];
var ioN=null,ioV=null;
function watch(w){if(!window.IntersectionObserver)return;if(!ioN){var f=function(k){return function(es){es.forEach(function(e){for(var i=0;i<views.length;i++)if(views[i].c===e.target){var w=views[i];w[k]=e.isIntersecting;if(k==="near"&&!e.isIntersecting&&w.small&&w.shown){w.shown=0;w.c.classList.remove("g3on");w.c.width=w.c.height=1}if(e.isIntersecting&&!w.shown)w.dirty=1}});kick()}};ioN=new IntersectionObserver(f("near"),{rootMargin:"320px 0px"});ioV=new IntersectionObserver(f("vis"),{threshold:.15})}
 if(w.vis===undefined&&w.small)w.vis=false;ioN.observe(w.c);ioV.observe(w.c)}
/* Every card on screen keeps moving. Each frame draws as many as the phone can take, the longest-waiting first, and time never stops for the others. */
var cap=4,base=17,gaps=[],good=0,ups=0;
function pace(raw){if(raw<4||raw>400)return;gaps.push(raw);if(gaps.length<24)return;var q=gaps.slice().sort(function(a,b){return a-b}),lo=q[3],md=q[12];gaps=[];
 /* low power mode runs the whole screen at 30 a second: that is the pace, not a slow phone */
 base=lo>28&&lo<38?33:lo<12?11:17;
 if(md>base*1.45){good=0;if(cap>1)cap=Math.max(1,cap-1);else if(tier<3&&md>base*1.7){tier++;dirtyAll()}}
 else if(md<base*1.18){good++;if(cap<6)cap+=.5;else if(tier>0&&good>10&&ups<3){tier--;ups++;good=0;dirtyAll()}}}
function dirtyAll(){for(var i=0;i<views.length;i++)views[i].dirty=1}
function loop(t){raf=0;if(!views.length)return;var raw=t-last,dt=Math.min(.25,raw/1000||.016);last=t;var moving=0,first=0,i,w,due=[];
 for(i=views.length-1;i>=0;i--)if(!views[i].c.isConnected){if(ioN){ioN.unobserve(views[i].c);ioV.unobserve(views[i].c)}views.splice(i,1)}
 if(ready&&!document.hidden){for(i=0;i<views.length;i++){w=views[i];if(w.on===false||(filt&&!filt(w)))continue;
  if(!w.shown){if((w.vis!==false||w.near)&&first<2){first++;step(w,0)}continue}
  if(w.vis===false)continue;w.acc=Math.min(1,(w.acc||0)+dt);var fps=w.fps||0;if(w.small){if(w.acc+.002<1/Math.min(fps||30,30))continue;due.push(w);continue}
  if(fps&&w.acc+.002<1/fps)continue;if(w.play!==false)moving++;step(w,w.acc);w.acc=0}
  if(due.length){due.sort(function(a,b){return b.acc-a.acc});var n=Math.max(1,Math.floor(cap)-(moving?1:0)-first),t0=performance.now();for(i=0;i<due.length&&i<n;i++){w=due[i];if(i&&performance.now()-t0>9)break;if(w.play!==false)moving++;step(w,w.acc);w.acc=0}}}
 if(moving&&!first)pace(raw);
 if(views.length)raf=requestAnimationFrame(loop)}
function swap(w,rc,act){w.rc=rc;w.act=act;w.u=0;w.yaw=w.y0=rc.yaw!=null?rc.yaw*R:-.6;w.pitch=w.p0=rc.pitch!=null?rc.pitch*R:.14;w.ty=null;w.vy=0;w.dirty=1}
function paint(w){if(ready){w.dirty=1;step(w,0)}}
function step(w,dt){prep(w.rc);if(!(w.u>=0))w.u=0;var dpr=Math.min(w.dpr||3,DPR[tier],window.devicePixelRatio||1),r=w.c,cw=r.clientWidth,ch=r.clientHeight;if(!cw||!ch)return;var W=Math.min(1500,Math.round(cw*dpr)),H=Math.round(W*ch/cw);if(r.width!==W||r.height!==H){r.width=W;r.height=H;w.dirty=1}
 if(w.play!==false){w.u=(w.u+dt*(w.speed||1)/w.rc.dur)%1;w.dirty=1}
 if(w.vy){w.yaw+=w.vy*dt;w.vy*=Math.pow(.02,dt);if(Math.abs(w.vy)<.02)w.vy=0;w.dirty=1}
 if(w.ty!=null){var k=1-Math.pow(.0008,dt);w.yaw+=(w.ty-w.yaw)*k;w.pitch+=(w.tp-w.pitch)*k;if(Math.abs(w.ty-w.yaw)<.004)w.ty=null;w.dirty=1}
 if(w.fo){var fg=w.fo.off?0:1;w.fo.k+=(fg-w.fo.k)*(1-Math.pow(.004,dt));if(Math.abs(fg-w.fo.k)<.004){w.fo.k=fg;if(!fg)w.fo=null}else w.dirty=1}
 var sy=0;if(w.sway){w.st=(w.st||0)+(w.play===false?0:dt);sy=Math.sin(w.st*.55)*w.sway}
 var act=w.act;if(w.pu){w.pu.t+=dt;var q=w.pu.t/1.5;if(q>=1)w.pu=null;else{act=new Float32Array(w.act||ZERO);w.pu.L.forEach(function(L){act[L]=Math.max(act[L]*(1-.55*Math.sin(q*Math.PI*3)*Math.sin(q*Math.PI*3)),.85*Math.pow(1-q,.6)*(.55+.45*Math.cos(q*Math.PI*6)))})}w.dirty=1}
 if(!w.dirty)return;w.dirty=0;w.sy=sy;try{var ctx=w.ctx||(w.ctx=r.getContext("2d"));draw(w.rc,w.u,{nt:NIGHT?NIGHT(w):0,w:W,h:H,yaw:w.yaw+sy,pitch:w.pitch,act:act,zoom:w.zoom,dark:w.dark,fo:w.fo,pad:w.pad,look:w.look,look2:w.look2||w.rc.look2,br:w.small?null:(w.bt=(w.bt||0)+(w.play===false?0:dt))});ctx.clearRect(0,0,W,H);ctx.drawImage(cv,0,0,W,H,0,0,W,H);if(POST)POST(w,ctx,W,H);if(!w.shown){w.shown=1;r.classList.add("g3on")}if(w.tick)w.tick(w)}catch(e){w.on=false;if(window.console)console.warn("3D",e&&e.message)}}
function view(c,rc,o){o=o||{};views=views.filter(function(x){return x.c!==c});var w={c:c,rc:rc,u:o.u||0,yaw:o.yaw!=null?o.yaw:(rc.yaw!=null?rc.yaw*R:-.6),pitch:o.pitch!=null?o.pitch:(rc.pitch!=null?rc.pitch*R:.14),act:o.act,play:o.play,speed:o.speed||1,small:o.small,max:o.max||6,fps:o.fps,dpr:o.dpr,zoom:o.zoom,dark:o.dark,tick:o.tick,sway:o.sway,look:o.look,look2:o.look2,tap:o.tap,pinch:o.pinch,dirty:1};w.y0=w.yaw;w.p0=w.pitch;views.push(w);if(o.drag)drag(w);watch(w);kick();return w}
function kick(){if(!raf&&views.length){last=performance.now();raf=requestAnimationFrame(loop)}}
function drag(w){var c=w.c,x=0,y=0,dn=0,lt=0,mv=0,t0=0,P={},z0=0,d0=0;c.style.touchAction=w.pinch?"none":"pan-y";
 function two(){var k=Object.keys(P);return k.length>1?Math.hypot(P[k[0]][0]-P[k[1]][0],P[k[0]][1]-P[k[1]][1]):0}
 c.addEventListener("pointerdown",function(e){P[e.pointerId]=[e.clientX,e.clientY];dn=1;mv=0;t0=e.timeStamp;x=e.clientX;y=e.clientY;w.vy=0;w.ty=null;lt=e.timeStamp;d0=two();z0=w.zoom||1;if(d0)mv=99;try{c.setPointerCapture(e.pointerId)}catch(z){}});
 c.addEventListener("pointermove",function(e){if(!dn||!P[e.pointerId])return;P[e.pointerId]=[e.clientX,e.clientY];if(w.pinch&&d0){w.zoom=cl(z0*two()/d0,1,4);w.dirty=1;return}var dx=e.clientX-x,dy=e.clientY-y,k=5.2/c.clientWidth;mv+=Math.abs(dx)+Math.abs(dy);if(mv<4)return;w.sway=0;if(w.sy){w.yaw+=w.sy;w.sy=0}w.yaw-=dx*k;w.pitch=cl(w.pitch+dy*k*.45,-.12,1.25);var d=Math.max(8,e.timeStamp-lt);w.vy=cl(-dx*k/d*1000*.6+w.vy*.4,-6,6);lt=e.timeStamp;x=e.clientX;y=e.clientY;w.dirty=1});
 function up(e){delete P[e.pointerId];if(d0&&Object.keys(P).length){var k=P[Object.keys(P)[0]];x=k[0];y=k[1];d0=0;return}if(dn&&e.timeStamp-lt>90)w.vy=0;if(dn&&mv<8&&e.type==="pointerup"&&e.timeStamp-t0<450&&w.tap){var b=c.getBoundingClientRect();w.tap(e.clientX-b.left,e.clientY-b.top)}dn=0;d0=0}
 c.addEventListener("pointerup",up);c.addEventListener("pointercancel",up);c.addEventListener("dblclick",function(){w.ty=w.y0;w.tp=w.p0;w.vy=0;w.zoom=1;w.dirty=1});c.addEventListener("wheel",function(e){if(!w.pinch)return;e.preventDefault();w.zoom=cl((w.zoom||1)*Math.exp(-e.deltaY*.0016),1,4);w.dirty=1},{passive:false})}
/* fly the camera to a muscle, or back to the whole body */
function focus(w,name){var L=name?B.labels.indexOf(name):-1,F=L>0&&B.foc[L];if(!F){if(w.fo)w.fo.off=1;w.ty=w.y0;w.tp=w.p0;w.vy=0;w.dirty=1;return false}
 /* try views around the current one, over the whole rep: face the muscle, stay near this side, no machine in the way */
 var rc=prep(w.rc),A=[],y0=w.y0||0,sc=-1e9,best=null;[0,.2,.4,.6,.8].forEach(function(u){muscles(solve(poseAt(rc,u)),texData);A.push([skin(F.L,texData),skin(F.R,texData)])});
 for(var s=0;s<2;s++)for(var i=-6;i<=6;i++)for(var j=0;j<4;j++){var ya=y0+i*28*R,pi=[.03,.24,.50,.85][j],d=[Math.sin(ya)*Math.cos(pi),Math.sin(pi),Math.cos(ya)*Math.cos(pi)],v=-.22*Math.abs(i)/6-.03*j;for(var k=0;k<5;k++)v+=Math.min(.86,dot(A[k][s].n,d))/5;if(v<sc)continue;for(k=0;k<5;k+=2)v-=.22*blocked(rc,mad(A[k][s].p,A[k][s].n,.02),d);if(v>sc){sc=v;best={o:s?F.R:F.L,y:ya,p:pi}}}
 var k0=w.fo?w.fo.k:0,t=w.yaw+Math.atan2(Math.sin(best.y-w.yaw),Math.cos(best.y-w.yaw));w.sway=0;w.fo={o:best.o,k:k0,d:2.0};w.ty=t;w.tp=best.p;w.vy=0;w.dirty=1;pulse(w,name);return true}
/* does the fixed equipment stand between a point and the camera? */
function blocked(rc,p,d){var g=rc._g,v=g.v,q=g.i,x=nrm(crs(d,[0,1,.01])),n=0;for(var r=-1;r<=1;r++){var o=mad(p,x,r*.13);for(var i=0;i<q.length;i+=3){var a=q[i]*9,b=q[i+1]*9,c=q[i+2]*9,e1x=v[b]-v[a],e1y=v[b+1]-v[a+1],e1z=v[b+2]-v[a+2],e2x=v[c]-v[a],e2y=v[c+1]-v[a+1],e2z=v[c+2]-v[a+2],hx=d[1]*e2z-d[2]*e2y,hy=d[2]*e2x-d[0]*e2z,hz=d[0]*e2y-d[1]*e2x,det=e1x*hx+e1y*hy+e1z*hz;if(det>-1e-9&&det<1e-9)continue;var f=1/det,sx=o[0]-v[a],sy=o[1]-v[a+1],sz=o[2]-v[a+2],u=f*(sx*hx+sy*hy+sz*hz);if(u<0||u>1)continue;var qx=sy*e1z-sz*e1y,qy=sz*e1x-sx*e1z,qz=sx*e1y-sy*e1x,w=f*(d[0]*qx+d[1]*qy+d[2]*qz);if(w<0||u+w>1)continue;var t=f*(e2x*qx+e2y*qy+e2z*qz);if(t>.01&&t<1.9){n++;break}}}return n/3}
function pulse(w,name){var a=[B.labels.indexOf(name)];if(name==="Chest")a.push(B.labels.indexOf("Upper Chest"));w.pu={L:a.filter(function(x){return x>0}),t:0};w.dirty=1}
/* which muscle is under a finger: pose every skin point, keep the nearest one to the camera around the tap */
function pick(w,x,y){if(!ready)return null;var c=w.c,cw=c.clientWidth,ch=c.clientHeight;prep(w.rc);muscles(solve(poseAt(w.rc,w.u||0)),texData);var fq=w.fo?skin(w.fo.o,texData):null,cam=fq?camFor(w.rc,w.yaw+(w.sy||0),w.pitch,cw/ch,w.zoom,mad(fq.p,fq.n,-.05),w.fo.d,w.fo.k,w.pad):camFor(w.rc,w.yaw+(w.sy||0),w.pitch,cw/ch,w.zoom,null,0,null,w.pad),m=cam.m,T=texData,f=BM.f,u=BM.u,bo=-1,bz=1e9,R2=13*13;
 for(var o=0;o<BM.n;o++){var b=o*44,k=u[b+16]*12,X=f[o*11],Y=f[o*11+1],Z=f[o*11+2],px=0,py=0,pz=0,s=0;for(var q=0;q<8;q++){var g=u[b+24+q];if(!g)continue;k=u[b+16+q]*12;s+=g;px+=g*(T[k]*X+T[k+1]*Y+T[k+2]*Z+T[k+3]);py+=g*(T[k+4]*X+T[k+5]*Y+T[k+6]*Z+T[k+7]);pz+=g*(T[k+8]*X+T[k+9]*Y+T[k+10]*Z+T[k+11])}px/=s;py/=s;pz/=s;
  var W=m[3]*px+m[7]*py+m[11]*pz+m[15],sx=((m[0]*px+m[4]*py+m[8]*pz+m[12])/W*.5+.5)*cw-x,sy=(.5-(m[1]*px+m[5]*py+m[9]*pz+m[13])/W*.5)*ch-y,d=sx*sx+sy*sy;if(d<R2){var e=W+d*.0004;if(e<bz){bz=e;bo=o}}}
 if(bo<0)return null;b=bo*44;var L=0,mw=0;for(q=0;q<4;q++)if(u[b+36+q]>mw){mw=u[b+36+q];L=u[b+32+q]}return mw>70?B.labels[L]:null}
function face(w,yaw,pitch){var t=yaw*R,c=w.yaw;while(t-c>Math.PI)t-=2*Math.PI;while(t-c<-Math.PI)t+=2*Math.PI;w.ty=t;w.tp=(pitch==null?6:pitch)*R;w.vy=0}
function load(url){if(ready)return Promise.resolve();if(load.p)return load.p;return load.p=(typeof url==="string"?fetch(url).then(function(r){if(!r.ok)throw new Error(r.status);return r.json()}):Promise.resolve(url)).then(function(d){setup(d);initGL();ready=true;kick();waiters.splice(0).forEach(function(f){f()})}).catch(function(e){failed=true;load.p=null;if(window.console)console.warn("3D unavailable",e&&e.message);throw e})}
return {_setup:setup,handRaw:function(h){return B.hand[h]},set post(f){POST=f},set night(f){NIGHT=f},get last(){return LD},get bones(){return B&&B.bones},fitD:function(hw,hh,asp,pad){var t=Math.tan(12*R),tv=t*(1-(pad?pad[0]+pad[1]:0));return Math.max(hw/(t*asp),hh/tv)},load:load,view:view,swap:swap,paint:paint,filter:function(f){filt=f},get tier(){return tier},draw:draw,face:face,focus:focus,pulse:pulse,pick:pick,phase:phase,act:actOf,part:part,Geo:Geo,C:C,kick:kick,solve:solve,poseAt:poseAt,prep:prep,stop:function(c){views=views.filter(function(x){return x.c!==c})},
 get ready(){return ready},get failed(){return failed},get canvas(){return cv},get labels(){return B&&B.labels},views:function(){return views},
 m:{add:add,sub:sub,mul:mul,mad:mad,dot:dot,crs:crs,len:len,nrm:nrm,lerp:lerp,mix:mix,mm:mm,mp:mp,md:md,rx:rx,ry:ry,rz:rz,tr:tr,sc:sc,stick:stick,axisM:axisM,at:at,cl:cl,ease:ease,rep:rep,R:R}}
})();
