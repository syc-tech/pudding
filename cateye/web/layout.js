/* Convex object positions; every arrow between distinct objects is one straight segment. */
(() => {
'use strict';
const EPS=0.01;
const cross=(a,b,c)=>(b.x-a.x)*(c.y-a.y)-(b.y-a.y)*(c.x-a.x);
function intersection(a,b,c,d) {
 const ab1=cross(a,b,c),ab2=cross(a,b,d),cd1=cross(c,d,a),cd2=cross(c,d,b);
 return ab1*ab2 < -EPS && cd1*cd2 < -EPS;
}
function hitsBox(a,b,box,pad=0) {
 const x=box.x-pad,y=box.y-pad,r=box.x+box.w+pad,t=box.y+box.h+pad;
 // Liang–Barsky clipping includes collinear contact with the padded rectangle.
 let lo=0,hi=1;const dx=b.x-a.x,dy=b.y-a.y;
 for(const [p,q]of [[-dx,a.x-x],[dx,r-a.x],[-dy,a.y-y],[dy,t-a.y]]){
  if(Math.abs(p)<EPS){if(q<0)return false;continue;}
  const u=q/p;if(p<0)lo=Math.max(lo,u);else hi=Math.min(hi,u);
  if(lo>hi)return false;
 }
 return hi>=0&&lo<=1;
}
const segments=points=>points.slice(1).map((p,i)=>[points[i],p]);
const crossings=(a,b)=>segments(a).reduce((sum,[p,q])=>sum+segments(b).filter(([r,s])=>intersection(p,q,r,s)).length,0);
function overlap(a,b,pad=0){return a.x<b.x+b.w+pad&&a.x+a.w+pad>b.x&&a.y<b.y+b.h+pad&&a.y+a.h+pad>b.y;}
// Optimize cyclic adjacency before assigning polygon coordinates. Direction does not
// affect adjacency, and expanding one morphism must not give it extra voting weight.
function perimeterOrder(nodes,routes) {
 const n=nodes.length;if(n<4)return nodes;
 const indices=new Map(nodes.map((node,i)=>[node.id,i])),pairs=new Map();
 for(const route of routes){
  let a=indices.get(route.source),b=indices.get(route.target);
  if(a===undefined||b===undefined||a===b)continue;
  if(a>b)[a,b]=[b,a];
  const key=a+':'+b;
  if(!pairs.has(key))pairs.set(key,{a,b,morphisms:new Set()});
  pairs.get(key).morphisms.add(route.edge?.original?.id||route.edge?.id||route.id);
 }
 const edges=[...pairs.values()].map(e=>({...e,weight:e.morphisms.size}));
 if(!edges.length)return nodes;
 function score(order){
  const at=[];order.forEach((id,i)=>at[id]=i);
  let perimeter=0,length=0,intersections=0;
  const diagonals=[];
  for(const edge of edges){
   const a=Math.min(at[edge.a],at[edge.b]),b=Math.max(at[edge.a],at[edge.b]);
   const distance=Math.min(b-a,n-b+a);
   if(distance===1)perimeter+=edge.weight;else diagonals.push({a,b,weight:edge.weight});
   length+=distance*edge.weight;
  }
  // Crossing chords have alternating endpoints around the polygon.
  if(n<=32)for(let i=0;i<diagonals.length;i++)for(let j=i+1;j<diagonals.length;j++){
   const a=diagonals[i],b=diagonals[j];
   if((a.a<b.a&&b.a<a.b&&a.b<b.b)||(b.a<a.a&&a.a<b.b&&b.b<a.b))intersections+=a.weight*b.weight;
  }
  return [perimeter,-intersections,-length];
 }
 const better=(a,b)=>a[0]>b[0]||(a[0]===b[0]&&(a[1]>b[1]||(a[1]===b[1]&&a[2]>b[2])));
 let best=nodes.map((_,i)=>i),bestScore=score(best);
 const consider=order=>{const next=score(order);if(better(next,bestScore)){best=order.slice();bestScore=next;return true;}return false;};
 if(n<=8){
  // Fix the first vertex to remove rotations; skip reflected duplicates.
  const order=[0],used=new Set(order);
  function visit(){
   if(order.length===n){if(order[1]<order[n-1])consider(order);return;}
   for(let i=1;i<n;i++)if(!used.has(i)){used.add(i);order.push(i);visit();order.pop();used.delete(i);}
  }
  visit();
 }else{
  // Bounded local search for larger diagrams keeps interaction responsive.
  let budget=2400,changed=true;
  while(changed&&budget>0){
   changed=false;
   for(let i=1;i<n-1&&budget>0;i++)for(let j=i+1;j<n&&budget>0;j++){
    const swap=best.slice();[swap[i],swap[j]]=[swap[j],swap[i]];budget--;
    if(consider(swap))changed=true;
    if(budget>0){const reverse=[...best.slice(0,i),...best.slice(i,j+1).reverse(),...best.slice(j+1)];budget--;if(consider(reverse))changed=true;}
   }
  }
 }
 return best.map(i=>nodes[i]);
}
function layout(nodes,routes) {
 nodes=perimeterOrder(nodes,routes);
 const count=nodes.length;
 const size=Math.max(100,...nodes.map(n=>Math.hypot(n.w,n.h)));
 const spacing=size+Math.max(140,...routes.map(r=>r.labelWidth));
 let radius=count<2?0:Math.max(spacing,spacing/(2*Math.sin(Math.PI/count)));
 let positions,paths,rects;
 function center(n){return {x:n.x+n.w/2,y:n.y+n.h/2};}
 // Intersect the ray from an interior anchor with the object's rectangular border.
 function boundary(n,a,b){
  const dx=b.x-a.x,dy=b.y-a.y;
  const tx=dx>0?(n.x+n.w-a.x)/dx:dx<0?(n.x-a.x)/dx:Infinity;
  const ty=dy>0?(n.y+n.h-a.y)/dy:dy<0?(n.y-a.y)/dy:Infinity;
  const t=Math.min(tx,ty);return {x:a.x+dx*t,y:a.y+dy*t};
 }
 function place(){
  positions=new Map(nodes.map((n,i)=>{
   let x=0,y=0;
   if(count===2)x=(i?1:-1)*radius/2;
   else if(count===3){[x,y]=[[-radius/2,-radius/2],[radius/2,-radius/2],[-radius/2,radius/2]][i];}
   else if(count>=4){const angle=-Math.PI/2+(count===4?-Math.PI/4:0)+i*2*Math.PI/count;x=radius*Math.cos(angle);y=radius*Math.sin(angle);}
   return [n.id,{...n,x:x-n.w/2,y:y-n.h/2}];
  }));
  rects=[...positions.values()];
  paths=routes.map(r=>{
   const source=positions.get(r.source),target=positions.get(r.target);
   const peers=routes.filter(p=>(p.source===r.source&&p.target===r.target)||(p.source===r.target&&p.target===r.source));
   const index=peers.indexOf(r),lane=index-(peers.length-1)/2;
   if(r.source===r.target){
    const start={x:source.x+source.w,y:source.y+(r.sourceOffset??source.h*.3)};
    const end={x:start.x,y:source.y+(r.targetOffset??source.h*.7)};
    const outer=start.x+55+index*32;
    return {...r,points:[start,{x:outer,y:start.y-18},{x:outer,y:end.y+18},end]};
   }
   const a=center(source),b=center(target),dx=b.x-a.x,dy=b.y-a.y,len=Math.hypot(dx,dy);
   // Canonical normal keeps opposing arrows in distinct parallel lanes.
   const sign=r.source<r.target?1:-1,nx=-dy/len*sign,ny=dx/len*sign;
   const shift=lane*Math.min(18,Math.min(source.w,source.h,target.w,target.h)*.6/Math.max(1,peers.length-1));
   a.x+=nx*shift;b.x+=nx*shift;
   a.y=r.sourceOffset==null?a.y+ny*shift:source.y+r.sourceOffset;
   b.y=r.targetOffset==null?b.y+ny*shift:target.y+r.targetOffset;
   return {...r,points:[boundary(source,a,b),boundary(target,b,a)]};
  });
 }
 // Enlarge the same polygon instead of bending a line around an unrelated object.
 for(let attempt=0;attempt<24;attempt++){
  place();
  const crowded=rects.some((a,i)=>rects.slice(i+1).some(b=>overlap(a,b,30)))||
   paths.some(p=>rects.some(n=>n.id!==p.source&&n.id!==p.target&&segments(p.points).some(([a,b])=>hitsBox(a,b,n,16))));
  if(!crowded)break;radius*=1.25;
 }
 const labelBoxes=[];
 for(const route of paths){
  const ordered=segments(route.points).sort((u,v)=>Math.hypot(v[1].x-v[0].x,v[1].y-v[0].y)-Math.hypot(u[1].x-u[0].x,u[1].y-u[0].y));
  const rect=c=>({x:c.x-route.labelWidth/2,y:c.y-15,w:route.labelWidth,h:30});
  const free=c=>{
   const box=rect(c);
   return !rects.some(n=>overlap(box,n,10))&&!labelBoxes.some(b=>overlap(box,b,8))&&
    !paths.some(p=>segments(p.points).some(([a,b])=>hitsBox(a,b,box,5)));
  };
  // Search progressively farther away instead of accepting an overlapping label.
  let best;
  for(let distance=22;distance<=2022&&!best;distance+=12){
   for(const [a,b]of ordered){
    const len=Math.hypot(b.x-a.x,b.y-a.y)||1,nx=-(b.y-a.y)/len,ny=(b.x-a.x)/len;
    const preferred=((a.y+b.y)/2>0?1:-1)*(ny<0?-1:1);
    candidateSearch: for(const t of [.5,.35,.65])for(const sign of [preferred,-preferred]){
     const c={x:a.x+(b.x-a.x)*t+nx*distance*sign,y:a.y+(b.y-a.y)*t+ny*distance*sign};
     if(free(c)){best=c;break candidateSearch;}
    }
    if(best)break;
   }
  }
  best=best||{x:Math.max(0,...rects.map(n=>n.x+n.w),...labelBoxes.map(b=>b.x+b.w))+route.labelWidth/2+40,y:0};
  route.label={x:best.x,y:best.y+5};route.labelBox=rect(best);labelBoxes.push(route.labelBox);
 }
 const boxes=[...positions.values(),...labelBoxes,...paths.flatMap(r=>r.points.map(p=>({x:p.x,y:p.y,w:0,h:0})))];
 const minX=boxes.length?Math.min(...boxes.map(b=>b.x))-40:0,minY=boxes.length?Math.min(...boxes.map(b=>b.y))-40:0;
 const maxX=boxes.length?Math.max(...boxes.map(b=>b.x+b.w))+40:400,maxY=boxes.length?Math.max(...boxes.map(b=>b.y+b.h))+40:280;
 return {positions,paths,bounds:{x:minX,y:minY,w:maxX-minX,h:maxY-minY}};
}
globalThis.CateyeLayout={layout,hitsBox,crossings,overlap,perimeterOrder};
})();
