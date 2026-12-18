import assert from 'node:assert/strict';
import fs from 'node:fs';
import vm from 'node:vm';
vm.runInThisContext(fs.readFileSync(new URL('../web/scaffold.js',import.meta.url),'utf8'));
const graph=JSON.parse(fs.readFileSync(new URL('../web/demos.json',import.meta.url))).demos.find(d=>d.id==='inventory-lens').graph;
const draft={namespace:'CateyeLens12345',state:'Demos.InventoryLens.Stock',focus:'Demos.InventoryLens.Quantity',get:null,put:null};
const choices=CateyeScaffold.candidates(graph,draft.state,draft.focus);
assert.ok(choices.get.some(e=>e.id==='Demos.InventoryLens.quantity'));
assert.deepEqual(choices.put.map(e=>e.id),['Demos.InventoryLens.setQuantity']);
assert.equal(CateyeScaffold.candidates(graph,draft.focus,draft.state).put.length,0);
const fresh=CateyeScaffold.generate(graph,draft);
assert.equal((fresh.match(/  sorry/g)||[]).length,5);
assert.match(fresh,/IsLens/);
const reused=CateyeScaffold.generate(graph,{...draft,get:'Demos.InventoryLens.quantity',put:'Demos.InventoryLens.setQuantity'});
assert.equal((reused.match(/  sorry/g)||[]).length,3);
assert.ok(!reused.includes('def get'));
assert.throws(()=>CateyeScaffold.generate(graph,{...draft,namespace:'Bad\nrun_cmd'}));
assert.throws(()=>CateyeScaffold.generate(graph,{...draft,focus:'Prod'}));
assert.throws(()=>CateyeScaffold.generate(graph,{...draft,put:'Demos.InventoryLens.receive'}));
assert.throws(()=>CateyeScaffold.name('Bad»\nrun_cmd'));
const placeholderTypes=['DraftState','DraftFocus'].map((localName,i)=>({id:'placeholder:type:'+i,localName,placeholder:true,closedType:true}));
const placeholderFunctions=[{id:'pg',localName:'readDraft',source:placeholderTypes[0].id,target:placeholderTypes[1].id},{id:'pp',localName:'writeDraft',source:'Prod',target:placeholderTypes[0].id,sourceArguments:placeholderTypes.map(n=>n.id)}].map(e=>({...e,placeholder:true,scaffoldCompatible:true}));
const placeholderGraph={nodes:placeholderTypes,edges:placeholderFunctions};
const placeholderDraft={...draft,state:placeholderTypes[0].id,focus:placeholderTypes[1].id,get:'pg',put:'pp'};
const placeholders=CateyeScaffold.generate(placeholderGraph,placeholderDraft);
assert.equal((placeholders.match(/  sorry/g)||[]).length,7);
assert.match(placeholders,/noncomputable def «DraftState» : Type/);
assert.match(placeholders,/«readDraft» \(s : «DraftState»\) : «DraftFocus»/);
assert.ok(!placeholders.includes('placeholder:'));
assert.throws(()=>CateyeScaffold.generate({...placeholderGraph,nodes:[{...placeholderTypes[0],localName:'get_put'},placeholderTypes[1]]},placeholderDraft),/unique/);
if(process.argv.includes('--emit'))process.stdout.write(process.argv.includes('--placeholders')?placeholders:process.argv.includes('--reuse')?reused:fresh);
else console.log('Scaffold names, exact role matching, missing maps, and existing-map reuse passed.');

// Draft expansion must respect direction and propagate missing/sorry dependencies.
const map=(id,source,target,status='checked')=>({id,name:id,source,target,status,methods:[],sorryPaths:[],evidence:{name:id}});
for(const kind of ['product','coproduct']){
 const out=kind==='coproduct';
 const routes=out?[['inl','inl','A','apex'],['inr','inr','B','apex']]:[['fst','fst','apex','A'],['snd','snd','apex','B']];
 const d={kind,namespace:'Test',assignments:{apex:'P',A:'A',B:'B'},routes,maps:{}};
 const structural=routes.map(([role,,s,t])=>({...map('draft:Test:'+role,d.assignments[s],d.assignments[t],'missing'),scaffold:true}));
 const original=map('f',out?'P':'X',out?'X':'P');
 const reverse=map('reverse',out?'X':'P',out?'P':'X');
 const edges=[original,reverse,...structural];
 const branches=CateyeScaffold.componentMorphisms(d,edges);
 assert.equal(branches.length,2);
 assert.deepEqual(branches.map(e=>[e.source,e.target]),out?[['A','X'],['B','X']]:[['X','A'],['X','B']]);
 assert.ok(branches.every(e=>e.status==='missing'&&e.composition.original===original));
 assert.equal(CateyeScaffold.componentMorphisms({...d,collapsed:true},edges).length,0);
 const selected={...d,maps:Object.fromEntries(routes.map(([role])=>[role,'draft:Test:'+role]))};
 const checkedEdges=edges.map(e=>e.scaffold?{...e,status:'checked',scaffold:false}:e);
 assert.ok(CateyeScaffold.componentMorphisms(selected,checkedEdges).every(e=>e.status==='checked'));
 assert.ok(CateyeScaffold.componentMorphisms(selected,checkedEdges.map(e=>e.id==='f'?{...e,status:'sorry'}:e)).every(e=>e.status==='sorry'));
 assert.equal(edges.length,4,'Expansion never mutates source graph');
}

// Constructor/field structure exists independently of any relationship draft.
const field=(name,typeName)=>({id:name,name,signature:typeName,typeName,location:{module:'Test'}});
const nat={id:'Nat',kind:'type',cases:[
 {name:'Nat.zero',signature:'Nat',fields:[],location:{module:'Init'}},
 {name:'Nat.succ',signature:'Nat → Nat',fields:[field('n','Nat')],location:{module:'Init'}}
]};
const natural=CateyeScaffold.structure(nat);
assert.equal(natural.kind,'coproduct');
assert.deepEqual(natural.parts.map(p=>p.typeName),['Unit','Nat']);
assert.match(natural.label,/zero : Unit \+ succ : Nat/);
const dispatch={id:'Dispatch',kind:'structure',cases:[{name:'Dispatch.mk',fields:[field('sku','Nat'),field('available','Nat')]}]};
assert.equal(CateyeScaffold.structure(dispatch).kind,'product');
assert.equal(CateyeScaffold.structure(dispatch).label,'Nat × Nat');
assert.equal(CateyeScaffold.structure({id:'Opaque',cases:[]}),null);
const dependent={...dispatch,cases:[{...dispatch.cases[0],fields:[field('n','Nat'),{...field('values','Vector n'),dependent:true}]}]};
assert.equal(CateyeScaffold.structure(dependent).kind,'dependentProduct');
assert.equal(CateyeScaffold.structuralDraft(dependent,'product','Test'),null);
const extension=CateyeScaffold.structuralDraft(nat,'coproduct','NatExtension');
assert.equal(extension.assignments.component0,'Unit');
assert.equal(extension.assignments.component1,'Nat');
assert.deepEqual(extension.structuralFunctions.map(e=>[e.name,e.source,e.target]),[
 ['Nat.zero','Unit','Nat'],['Nat.succ','Nat','Nat']]);
assert.ok(extension.structuralFunctions.every(e=>e.status==='checked'));
assert.equal(CateyeScaffold.structuralDraft(dispatch,'coproduct','Test'),null);
const projectionDraft=CateyeScaffold.structuralDraft(dispatch,'product','DispatchExtension');
assert.deepEqual(projectionDraft.structuralFunctions.map(e=>e.name),['Dispatch.sku','Dispatch.available']);
assert.equal(dispatch.cases[0].fields.length,2,'Structure detection never mutates exported declarations');
