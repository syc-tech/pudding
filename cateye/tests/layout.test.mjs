import assert from 'node:assert/strict';
import fs from 'node:fs';
import vm from 'node:vm';
const context=vm.createContext({});
for(const file of ['web/layout.js'])vm.runInContext(fs.readFileSync(file,'utf8'),context);
const {layout,hitsBox,overlap,perimeterOrder}=context.CateyeLayout;
function check(nodes,routes,name){
 const result=layout(nodes,routes),boxes=[...result.positions.values()];
 for(let i=0;i<boxes.length;i++)for(let j=i+1;j<boxes.length;j++)assert.ok(!overlap(boxes[i],boxes[j],10),name+' object overlap');
 for(const path of result.paths){
  if(path.source!==path.target)assert.equal(path.points.length,2,name+' arrows must be single straight segments');
  for(const box of boxes){
   assert.ok(!overlap(path.labelBox,box,8),name+' label/object overlap '+path.id);
   if(box.id===path.source||box.id===path.target)continue;
   for(let i=1;i<path.points.length;i++)assert.ok(!hitsBox(path.points[i-1],path.points[i],box,8),name+' edge/object overlap '+path.id+' '+box.id);
  }
  for(const other of result.paths){
   if(other!==path)assert.ok(!overlap(path.labelBox,other.labelBox,5),name+' label/label overlap');
   for(let i=1;i<other.points.length;i++)assert.ok(!hitsBox(other.points[i-1],other.points[i],path.labelBox,3),name+' edge/label overlap');
  }
 }
 return result;
}
for(const {id:demo,graph} of JSON.parse(fs.readFileSync('.cateye/demos/graph.json')).demos){
 for(const expanded of [false,true]){
  const nodes=graph.nodes.map(n=>({id:n.id,w:expanded?205:160,h:78+(expanded?n.cases.length*34+12:0)}));
  const routes=graph.edges.flatMap(e=>{
   const eqs=e.methods.flatMap(m=>m.equations),branches=expanded&&eqs.length?eqs:[null];
   return branches.map((q,i)=>{const offset=(id,c)=>{const k=graph.nodes.find(n=>n.id===id).cases.findIndex(n=>n.name===c);return expanded&&k>=0?95+k*34:null;};return{edge:e,id:e.id+':'+i,source:e.source,target:e.target,sourceOffset:offset(e.source,q?.sourceCase),targetOffset:offset(e.target,q?.targetCase),labelWidth:expanded?180:90};});
  });
  const geometry=check(nodes,routes,demo+(expanded?' expanded':''));
  if(['product','coproduct'].includes(demo)){
   const order=[...geometry.positions.keys()],a=order.indexOf(graph.scope+'.A'),b=order.indexOf(graph.scope+'.B');
   assert.equal(Math.abs(a-b),2,demo+' factors/summands must be opposite');
   const perimeter=graph.edges.filter(e=>{const d=Math.abs(order.indexOf(e.source)-order.indexOf(e.target));return d===1||d===3;});
   assert.equal(perimeter.length,4,demo+' has a morphism on each square edge');
   const collapsed=graph.edges.map(e=>({edge:e,id:e.id,source:e.source,target:e.target}));
   assert.deepEqual(Array.from(perimeterOrder(nodes,collapsed),n=>n.id),order,'Expansion preserves vertex order');
  }

 }
}
check(['A','B','C','D'].map(id=>({id,w:160,h:110})),
 [['A','B'],['B','C'],['C','A'],['B','A'],['A','D'],['D','D'],['A','B']].map(([source,target],i)=>({id:String(i),source,target,sourceOffset:null,targetOffset:null,labelWidth:180})),
 'cycles, loops, and parallel arrows');
for(const count of [3,4,5,6,8]){
 const ns=Array.from({length:count},(_,i)=>({id:String(i),w:150,h:78}));
 const rs=ns.flatMap((n,i)=>ns.slice(i+1).map(m=>({id:n.id+m.id,source:n.id,target:m.id,labelWidth:70})));
 const g=check(ns,rs,'complete polygon '+count);
 const pts=[...g.positions.values()].map(n=>({x:n.x+n.w/2,y:n.y+n.h/2}));
 if(count===3){assert.equal(pts[0].y,pts[1].y);assert.equal(pts[0].x,pts[2].x);}
 else {
  const sides=pts.map((p,i)=>Math.hypot(p.x-pts[(i+1)%count].x,p.y-pts[(i+1)%count].y));
  assert.ok(Math.max(...sides)-Math.min(...sides)<1e-6,'Regular polygon sides');
  const radii=pts.map(p=>Math.hypot(p.x,p.y));
  assert.ok(Math.max(...radii)-Math.min(...radii)<1e-6,'Common circumcircle');
 }
}
console.log('Convex layouts, right triangle, square, regular polygons, straight arrows, and label clearance passed.');

// A scrambled cycle has a fully occupied perimeter; names do not encode the order.
for(const count of [5,7,10]){
 const ns=Array.from({length:count},(_,i)=>({id:String(i)}));
 const cycle=[...ns.filter((_,i)=>i%2===0),...ns.filter((_,i)=>i%2===1)];
 const rs=cycle.map((node,i)=>({id:'f'+i,source:node.id,target:cycle[(i+1)%count].id}));
 const order=Array.from(perimeterOrder(ns,rs),n=>n.id);
 assert.equal(rs.filter(e=>{const d=Math.abs(order.indexOf(e.source)-order.indexOf(e.target));return d===1||d===count-1;}).length,count,'Cycle edges belong on the perimeter');
 assert.deepEqual(Array.from(perimeterOrder(ns,[...rs].reverse()),n=>n.id),order,'Route enumeration does not alter ordering');
}
