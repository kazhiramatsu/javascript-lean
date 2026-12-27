import Test262KeyedValid
import Test262Reflexivity

/-!
Small source controls and kernel dependency checks.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedValid
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.Keyed.RoundTrip.Trace.unique
#print axioms JsProof.Objects.Keyed.RoundTrip.Trace.valid
#print axioms JsProof.Objects.Keyed.RoundTrip.singleton_hit
#print axioms JsProof.Objects.Keyed.RoundTrip.hole_hit
#print axioms JsProof.Objects.Keyed.RoundTrip.erased
#print axioms JsProof.Objects.Keyed.RoundTrip.replaced
#print axioms JsProof.Objects.Keyed.RoundTrip.map_round_trip
#print axioms JsProof.Objects.Keyed.RoundTrip.set_round_trip
#print axioms JsProof.Objects.Keyed.RoundTrip.map_constructor
#print axioms JsProof.Objects.Keyed.RoundTrip.set_constructor
#print axioms JsProof.Objects.Keyed.RoundTrip.Trace.append
#print axioms JsProof.Objects.Keyed.RoundTrip.nan_map
#print axioms JsProof.Objects.Keyed.RoundTrip.nan_set
#print axioms JsProof.Objects.Keyed.RoundTrip.all_nan
#print axioms JsProof.Test262.KeyedValid.parse
#print axioms JsProof.Test262.KeyedValid.Program.both
#print axioms JsProof.Test262.KeyedValid.Read.lex
#print axioms JsProof.Test262.KeyedValid.NanInputs.parse
#print axioms JsProof.Test262.KeyedValid.NanInputs.inputs_nan
#print axioms JsProof.Test262.KeyedValid.NanInputs.all_indices
#print axioms JsProof.Test262.KeyedValid.NanInputs.checked
#print axioms JsProof.Test262.KeyedValid.NanInputs.passBoth
#print axioms JsProof.Test262.KeyedValid.compatible
#print axioms JsProof.Test262.KeyedValid.prepare_sound
#print axioms JsProof.Test262.KeyedValid.declared
#print axioms JsProof.Test262.KeyedValid.round_all
#print axioms JsProof.Test262.KeyedValid.Block.correct
#print axioms JsProof.Test262.KeyedValid.blocks_read
#print axioms JsProof.Test262.KeyedValid.parsed
#print axioms JsProof.Test262.KeyedValid.all_blocks
#print axioms JsProof.Test262.KeyedValid.verified
#print axioms JsProof.Test262.KeyedValid.passBoth

def accepted (parts : Parts) : Bool := (parse parts).any Program.both

def nanOK (s : String) : Bool :=
  match lexAll s with
  | .error _ => false
  | .ok ts => NanInputs.accept ts

theorem test_both : accepted ⟨"const foo=-0;let bar;",["{const table=new Map([[foo,foo]]);assert.sameValue(table.size,1);assert.sameValue(table.has(foo),true);assert.sameValue(table.get(foo),foo);table.delete(foo);assert.sameValue(table.size,0);assert.sameValue(table.has(foo),false);table.set(foo,foo);assert.sameValue(table.size,1);assert.sameValue(table.has(foo),true);assert.sameValue(table.get(foo),foo);};","{const bag=new Set([bar,bar]);assert.sameValue(bag.size,1);assert.sameValue(bag.has(bar),true);bag.delete(bar);assert.sameValue(bag.size,0);bag.add(bar);assert.sameValue(bag.has(bar),true);assert.sameValue(bag.size,1);};"]⟩ = true :=
  by kernel_rfl

theorem test_typed : accepted ⟨"const a=5n;const b=BigInt(\"23\");const arr=new BigInt64Array([a,b]);",["{const table=new Map([[arr,arr]]);assert.sameValue(table.size,1);assert.sameValue(table.has(arr),true);assert.sameValue(table.get(arr),arr);table.delete(arr);assert.sameValue(table.size,0);assert.sameValue(table.has(arr),false);table.set(arr,arr);assert.sameValue(table.size,1);assert.sameValue(table.has(arr),true);assert.sameValue(table.get(arr),arr);};"]⟩ = true :=
  by kernel_rfl

theorem test_mismatch : accepted ⟨"const a=5;const b=BigInt(\"23\");const arr=new BigInt64Array([a,b]);",["{const table=new Map([[arr,arr]]);assert.sameValue(table.size,1);assert.sameValue(table.has(arr),true);assert.sameValue(table.get(arr),arr);table.delete(arr);assert.sameValue(table.size,0);assert.sameValue(table.has(arr),false);table.set(arr,arr);assert.sameValue(table.size,1);assert.sameValue(table.has(arr),true);assert.sameValue(table.get(arr),arr);};"]⟩ = false :=
  by kernel_rfl

theorem test_syntaxError : accepted ⟨"const a=5n;const b=BigInt(\"2.5\");const arr=new BigInt64Array([a,b]);",["{const table=new Map([[arr,arr]]);assert.sameValue(table.size,1);assert.sameValue(table.has(arr),true);assert.sameValue(table.get(arr),arr);table.delete(arr);assert.sameValue(table.size,0);assert.sameValue(table.has(arr),false);table.set(arr,arr);assert.sameValue(table.size,1);assert.sameValue(table.has(arr),true);assert.sameValue(table.get(arr),arr);};"]⟩ = false :=
  by kernel_rfl

theorem test_power : accepted ⟨"const a=2 ** 20 - 7;const b=19;const out=new Uint32Array([a,b]);",["{const bag=new Set([a,a]);assert.sameValue(bag.size,1);assert.sameValue(bag.has(a),true);bag.delete(a);assert.sameValue(bag.size,0);bag.add(a);assert.sameValue(bag.has(a),true);assert.sameValue(bag.size,1);};","{const table=new Map([[out,out]]);assert.sameValue(table.size,1);assert.sameValue(table.has(out),true);assert.sameValue(table.get(out),out);table.delete(out);assert.sameValue(table.size,0);assert.sameValue(table.has(out),false);table.set(out,out);assert.sameValue(table.size,1);assert.sameValue(table.has(out),true);assert.sameValue(table.get(out),out);};"]⟩ = true :=
  by kernel_rfl

theorem test_powerSplit : accepted ⟨"const a=2 * * 20 - 7;const b=19;const out=new Uint32Array([a,b]);",["{const bag=new Set([a,a]);assert.sameValue(bag.size,1);assert.sameValue(bag.has(a),true);bag.delete(a);assert.sameValue(bag.size,0);bag.add(a);assert.sameValue(bag.has(a),true);assert.sameValue(bag.size,1);};"]⟩ = false :=
  by kernel_rfl

theorem test_opaque : accepted ⟨"const k=new WeakRef({});const t=Symbol(\"erased\");const f=()=>{};const c=class{};const o=function(){};",["{const bag=new Set([k,k]);assert.sameValue(bag.size,1);assert.sameValue(bag.has(k),true);bag.delete(k);assert.sameValue(bag.size,0);bag.add(k);assert.sameValue(bag.has(k),true);assert.sameValue(bag.size,1);};","{const table=new Map([[t,t]]);assert.sameValue(table.size,1);assert.sameValue(table.has(t),true);assert.sameValue(table.get(t),t);table.delete(t);assert.sameValue(table.size,0);assert.sameValue(table.has(t),false);table.set(t,t);assert.sameValue(table.size,1);assert.sameValue(table.has(t),true);assert.sameValue(table.get(t),t);};","{const bag=new Set([c,c]);assert.sameValue(bag.size,1);assert.sameValue(bag.has(c),true);bag.delete(c);assert.sameValue(bag.size,0);bag.add(c);assert.sameValue(bag.has(c),true);assert.sameValue(bag.size,1);};"]⟩ = true :=
  by kernel_rfl

theorem test_weakRef : accepted ⟨"const k=new WeakRef(0);const t=Symbol(\"erased\");const f=()=>{};const c=class{};const o=function(){};",["{const bag=new Set([k,k]);assert.sameValue(bag.size,1);assert.sameValue(bag.has(k),true);bag.delete(k);assert.sameValue(bag.size,0);bag.add(k);assert.sameValue(bag.has(k),true);assert.sameValue(bag.size,1);};"]⟩ = false :=
  by kernel_rfl

theorem test_duplicate : accepted ⟨"const foo=-0;let bar;const foo=-0;let bar;",["{const table=new Map([[foo,foo]]);assert.sameValue(table.size,1);assert.sameValue(table.has(foo),true);assert.sameValue(table.get(foo),foo);table.delete(foo);assert.sameValue(table.size,0);assert.sameValue(table.has(foo),false);table.set(foo,foo);assert.sameValue(table.size,1);assert.sameValue(table.has(foo),true);assert.sameValue(table.get(foo),foo);};"]⟩ = false :=
  by kernel_rfl

theorem test_intrinsic : accepted ⟨"const foo=-0;let bar;const Map=0;",["{const table=new Map([[foo,foo]]);assert.sameValue(table.size,1);assert.sameValue(table.has(foo),true);assert.sameValue(table.get(foo),foo);table.delete(foo);assert.sameValue(table.size,0);assert.sameValue(table.has(foo),false);table.set(foo,foo);assert.sameValue(table.size,1);assert.sameValue(table.has(foo),true);assert.sameValue(table.get(foo),foo);};"]⟩ = false :=
  by kernel_rfl

theorem test_unknown : accepted ⟨"const foo=-0;let bar;",["{const table=new Map([[missing,missing]]);assert.sameValue(table.size,1);assert.sameValue(table.has(missing),true);assert.sameValue(table.get(missing),missing);table.delete(missing);assert.sameValue(table.size,0);assert.sameValue(table.has(missing),false);table.set(missing,missing);assert.sameValue(table.size,1);assert.sameValue(table.has(missing),true);assert.sameValue(table.get(missing),missing);};"]⟩ = false :=
  by kernel_rfl

theorem test_shadow : accepted ⟨"let table;",["{const table=new Map([[table,table]]);assert.sameValue(table.size,1);assert.sameValue(table.has(table),true);assert.sameValue(table.get(table),table);table.delete(table);assert.sameValue(table.size,0);assert.sameValue(table.has(table),false);table.set(table,table);assert.sameValue(table.size,1);assert.sameValue(table.has(table),true);assert.sameValue(table.get(table),table);};"]⟩ = false :=
  by kernel_rfl

theorem test_deleteWrong : accepted ⟨"const foo=-0;let bar;",["{const table=new Map([[foo,foo]]);assert.sameValue(table.size,1);assert.sameValue(table.has(foo),true);assert.sameValue(table.get(foo),foo);table.delete(bar);assert.sameValue(table.size,0);assert.sameValue(table.has(foo),false);table.set(foo,foo);assert.sameValue(table.size,1);assert.sameValue(table.has(foo),true);assert.sameValue(table.get(foo),foo);};"]⟩ = false :=
  by kernel_rfl

theorem test_assertWrong : accepted ⟨"const foo=-0;let bar;",["{const bag=new Set([bar,bar]);assert.sameValue(bag.size,1);assert.sameValue(bag.has(bar),true);bag.delete(bar);assert.sameValue(bag.size,1);bag.add(bar);assert.sameValue(bag.has(bar),true);assert.sameValue(bag.size,1);};"]⟩ = false :=
  by kernel_rfl

theorem test_badOrder : accepted ⟨"const foo=-0;let bar;",["{const bag=new Set([foo,bar]);assert.sameValue(bag.size,1);assert.sameValue(bag.has(bar),true);bag.delete(bar);assert.sameValue(bag.size,0);bag.add(bar);assert.sameValue(bag.has(bar),true);assert.sameValue(bag.size,1);};"]⟩ = false :=
  by kernel_rfl

theorem test_token : accepted ⟨"const foo=-0;let bar;",["{const table=new Map([[foo,foo]]);assert.sameValue(table.size,1);assert.sameValue(table.has(foo),true);assert.sameValue(table.get(foo),foo);table.delete(foo);assert.sameValue(table.size,0);assert.sameValue(table.has(foo),false);table.set(foo,foo);assert.sameValue(table.size,1);assert.sameValue(table.has(foo),true);assert.sameValue(table.get(foo),foo);}; junk"]⟩ = false :=
  by kernel_rfl

theorem test_none : accepted ⟨"const foo=-0;let bar;",[]⟩ = false :=
  by kernel_rfl

theorem test_trivia : accepted ⟨"const foo=-0;let bar;/*",["{const table=new Map([[foo,foo]]);assert.sameValue(table.size,1);assert.sameValue(table.has(foo),true);assert.sameValue(table.get(foo),foo);table.delete(foo);assert.sameValue(table.size,0);assert.sameValue(table.has(foo),false);table.set(foo,foo);assert.sameValue(table.size,1);assert.sameValue(table.has(foo),true);assert.sameValue(table.get(foo),foo);};"]⟩ = false :=
  by kernel_rfl

theorem test_nanMap : nanOK "var sample = new Map(); NaNs.forEach(function(x,n){var had=n>0;assert.sameValue(sample.has(x),had,\"q\"+n+\"?\");assert.sameValue(sample.get(x),had?n-1:undefined);sample.set(x,n);assert.sameValue(sample.size,1);assert.sameValue(sample.get(NaN),n);});" = true :=
  by kernel_rfl

theorem test_nanSet : nanOK "var example = new Set(); NaNs.forEach(function(k,j){var prev=j>0;assert.sameValue(example.has(k),prev);example.add(k);assert.sameValue(example.size,1,\"n=\"+j+\".\");assert.sameValue(example.has(NaN),true);});" = true :=
  by kernel_rfl

theorem test_nanLabel : nanOK "var sample = new Map(); NaNs.forEach(function(x,n){var had=n>0;assert.sameValue(sample.has(x),had,\"q\"+n+\"?\");assert.sameValue(sample.get(x),had?n-2:undefined);sample.set(x,n);assert.sameValue(sample.size,1);assert.sameValue(sample.get(NaN),n);});" = false :=
  by kernel_rfl

theorem test_alias : nanOK "var example = new Set(); NaNs.forEach(function(k,j){var j=j>0;assert.sameValue(example.has(k),j);example.add(k);assert.sameValue(example.size,1,\"n=\"+j+\".\");assert.sameValue(example.has(NaN),true);});" = false :=
  by kernel_rfl

theorem test_nanSize : nanOK "var example = new Set(); NaNs.forEach(function(k,j){var prev=j>0;assert.sameValue(example.has(k),prev);example.add(k);assert.sameValue(example.size,0,\"n=\"+j+\".\");assert.sameValue(example.has(NaN),true);});" = false :=
  by kernel_rfl
end JsProof.Test262.KeyedValid
