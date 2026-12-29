import Test262IteratorDraftRead
import Test262Reflexivity

/-!
Data-property descriptors, assignment checks, deletion and receiver
lookups. Constructor and property helpers have different harnesses.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorDraft
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii fn hidden Probe)

def inspected (m : Method) : Option Text → ObjectId × Key
  | none => (m.owner,key m.key)
  | some field => (m.id,.string field)

def verifies (m : Method) (field : Option Text) (q : Probe) :=
  (q.run graph (inspected m field).1 (inspected m field).2).isSome

def check (properties : Bool) : Program → Bool
  | .metadata m f q => properties && verifies m f q
  | .construct => !properties

def Passed (properties : Bool) : Program → Prop
  | .metadata m field q =>
    let (i,k) := inspected m field
    properties = true ∧ Installed m ∧
      ∃ d t, GeneratorMeta.Probed graph i k q d t ∧
        (field = none → d = .data (.object m.id) true false true)
  | .construct => properties = false ∧ Attempt

theorem method_descriptor {m : Method} {q d t}
    (ok : GeneratorMeta.Probed graph m.owner (key m.key) q d t) :
    d = .data (.object m.id) true false true := by
  obtain ⟨_,o,_,_,_,_,_,node,own,_⟩ := ok
  cases m <;> cases node <;> exact Option.some.inj own.symm

theorem checked {properties p} (ok : check properties p = true) : Passed properties p := by
  cases p with
  | metadata m f q =>
    rw [check,Bool.and_eq_true] at ok
    refine ⟨ok.1,installed m,?_⟩
    have yes := ok.2
    cases step : q.run graph (inspected m f).1 (inspected m f).2 with
    | none => rw [verifies,step] at yes;cases yes
    | some entry =>
      obtain ⟨d,t⟩ := entry
      exact ⟨d,t,GeneratorMeta.probed step,fun eq => method_descriptor (q:=q) (t:=t)
        (GeneratorMeta.probed (by cases eq; exact step))⟩
  | construct =>
    cases properties with
    | false => exact ⟨rfl,rejected⟩
    | true => cases ok

def Pass (properties strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed properties p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {properties : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : check properties p = true) (mode : Bool) : Pass properties mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,checked yes⟩

end JsProof.Test262.IteratorDraft
