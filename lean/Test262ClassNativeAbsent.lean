import Test262ClassNativeSlice
import ObjectDefaultDerived

/-!
Missing DataView buffer and Promise executor arguments fail before
allocation. The ordinary heritage machine deliberately leaves these
cases unsupported. Use the explicit default derived call stages to
cover these two requirements and distinguish a constructor fault.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassNative
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Installed Memory)
open Heritage (World Builtin Arg Body Fault Input Birth)
open TypedArrays (Element Fixed)

def noInput : Input → Bool
  | .absent => true
  | _ => false

def absentNative (w : World) (fn : ObjectId) (arg : Input) (target : ObjectId) :
    SuperCall.Reply World Fault ObjectId :=
  if fn = w.root.ctor ∧ fn ≠ target ∧ noInput arg = true ∧
      (w.base = .view ∨ w.base = .promise) then
    (.error (.thrown .typeError),w)
  else (.error .unsupported,w)

def absentMethods (cls : Installed) (base : ObjectId) :
    DefaultDerived.Methods World Fault ObjectId Input ObjectId where
  parent s := match Heritage.superId s cls.ctor with
    | some id => (.ok id,s)
    | none => (.error .unsupported,s)
  constructor id := decide (id = base)
  typeError := .unsupported
  construct := absentNative
  elements s _ := (.ok (),s)

def absent (w : World) (name : String) : Option World := do
  let (cls,.default) ← Heritage.bodyFor w name | none
  guard (Heritage.linked w cls)
  let (.stopped .construct (.thrown .typeError),t) :=
    DefaultDerived.run (absentMethods cls w.root.ctor) .absent cls.ctor w | none
  return t

def Absent (w : World) (name : String) (t : World) :=
  ∃ cls, Heritage.bodyFor w name = some (cls,.default) ∧ Heritage.linked w cls = true ∧
    SuperCall.Evaluates ((absentMethods cls w.root.ctor).ops .absent) cls.ctor w
      (.stopped .construct (.thrown .typeError),t)

theorem rejected {w name t} (ok : absent w name = some t) : Absent w name t := by
  obtain ⟨⟨cls,body⟩,found,more⟩ := unpack ok
  cases body <;> try cases more
  obtain ⟨_,linked,done⟩ := unpack more
  refine ⟨_,found,guarded linked,SuperCall.run_iff.mp ?_⟩
  change DefaultDerived.run (absentMethods cls w.root.ctor) .absent cls.ctor w = _
  cases result : DefaultDerived.run (absentMethods cls w.root.ctor) .absent cls.ctor w with
  | mk out u =>
    rw [result] at done
    cases out with
    | stopped stage error =>
      cases stage <;> try cases done
      cases error with
      | unsupported => cases done
      | thrown e => cases e <;> cases done;rfl
    | _ => cases done

theorem before_allocation {w name t} (ok : Absent w name t) :
    w = t ∧ (w.base = .view ∨ w.base = .promise) := by
  obtain ⟨cls,_,_,call⟩ := ok
  cases call with
  | construct lookup args _ raised =>
    dsimp only [DefaultDerived.Methods.ops,absentMethods] at lookup args raised
    split at lookup <;> cases lookup
    cases args
    rw [absentNative] at raised
    split at raised
    · rename_i h
      cases raised
      exact ⟨rfl,h.2.2.2⟩
    · cases raised
end JsProof.Test262.ClassNative
