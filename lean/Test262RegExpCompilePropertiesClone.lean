import Test262RegExpCompilePropertiesInstall

/-! Successful copies preserve the observer bindings and do not
consult the installed accessors. Conversion and call implementations
can be varied independently while preserving the exact output heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCompileProperties
open Objects
open RegExpRecompile (Machine method runtime)
open Objects.RegExpRecompile (Runtime Compiled changed copied untouched compiled_iff)
open RegExpExec (lastKey)

def transfer (m : Machine) (i j : ObjectId) : Option Machine := do
  let _ ← m.slots i
  let p ← m.slots j
  let o ← m.heap.node i
  let some (.data _ true false false) := o.own lastKey | none
  let .valid code ← runtime.classify p.source p.flags | none
  return changed m i o p code

structure Transfer (m : Machine) (i j : ObjectId) (t : Machine) : Prop where
  same : ∀ r : Runtime RegExpCell.Rule StringScripts.State, r.classify = runtime.classify →
    Compiled r m (.object i) (.object j) .undef (.returned i,t)
  frame : ∀ x, x ≠ i → t.slots x = m.slots x ∧ t.heap.node x = m.heap.node x
  own : ∃ o updated, m.heap.node i = some o ∧ t.heap.node i = some updated ∧
    ∀ k, k ≠ lastKey → updated.own k = o.own k

theorem transferred (ok : transfer m i j = some t) : Transfer m i j t := by
  obtain ⟨q,first,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨p,second,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨o,node,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next cursor =>
    obtain ⟨d,decode,done⟩ := Assign.bind_some_iff.mp rest
    cases d with
    | invalid => cases done
    | valid code =>
      cases done
      refine ⟨?_,fun _ ne => untouched m p code ne,
        ⟨o,_,node,Heap.node_setNode node _,fun _ ne => Objects.RegExpRecompile.retained o ne⟩⟩
      intro r eq
      apply compiled_iff.mp
      exact copied r first second node cursor (by rw [eq];exact decode)
  next => cases rest

def clone (m : Machine) (left right : String) : Option Machine := do
  let i ← reference m left
  if test m.heap (method i) then
    let j ← reference m right
    transfer m i j
  else none

def Cloned (m : Machine) (left right : String) (t : Machine) :=
  ∃ i j, Reference m left i ∧ Read m.heap (method i) ∧ Reference m right j ∧ Transfer m i j t

theorem cloned (ok : clone m left right = some t) : Cloned m left right t := by
  obtain ⟨i,first,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next found =>
    obtain ⟨j,second,done⟩ := Assign.bind_some_iff.mp rest
    exact ⟨i,j,referenced first,read found,referenced second,transferred done⟩
  next => cases rest

end JsProof.Test262.RegExpCompileProperties
