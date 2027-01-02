import JModelArraySetterGetter

/-! The success of a prefix supplies the exact heap on which its
suffix starts. A throwing prefix finishes the getter immediately,
without rolling back a captured assignment. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArraySetterVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence insist runs_iff effect_of_implements)
open Flow.Linear.Gate (receiving)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)
open Test262.SetterScripts (V Realm Registry Machine State)
open Test262.SearchEffects.HookFlow (Code ResultCode)
variable {entries : Registry} {h t u : Realm} {i : ObjectId} {k : Key} {v : V}

open Test262.SearchEffects (Action End)
open Test262.SearchEffects.HookFlow (last)
variable {xs ys : List Action} {self : V} {result : End} {out : Objects.Completion V}

theorem appended (past : Runs machine (actions entries xs) h (.normal ()) t) :
    ∀ {out : Objects.Completion Unit},
      Runs machine (actions entries (xs ++ ys)) h out u ↔
      Runs machine (actions entries ys) t out u := by
  induction xs generalizing h with
  | nil =>
    rw [runs_iff] at past
    cases past
    exact fun {_} => Iff.rfl
  | cons a xs ih =>
    rw [runs_iff,actions,Flow.ObjectEffect.next,sequence] at past
    cases hit : effect (action entries a) h with
    | none => rw [hit] at past; cases past
    | some pair =>
      obtain ⟨status,next⟩ := pair
      rw [hit] at past
      cases status with
      | normal =>
        intro out
        rw [List.cons_append,runs_iff,actions,Flow.ObjectEffect.next,sequence,hit]
        exact runs_iff.symm.trans (ih (h:=next) (runs_iff.mpr past))
      | _ => cases past

theorem getter_after (past : Runs machine (actions entries xs) h (.normal ()) t) :
    Runs machine (body entries self (.simple ⟨xs ++ ys,result⟩)) h out u ↔
      Runs machine (body entries self (.simple ⟨ys,result⟩)) t out u := by
  rw [body,body,Flow.ObjectEffect.next,Flow.ObjectEffect.next,Runs.bind_iff,Runs.bind_iff]
  exact ⟨fun ⟨_,_,start,finish⟩ => ⟨_,_,(appended past).mp start,finish⟩,
    fun ⟨_,_,start,finish⟩ => ⟨_,_,(appended past).mpr start,finish⟩⟩

theorem remembered {a key b owner getter setter en conf start ready}
    (past : Runs machine (actions entries xs) h (.normal ()) start)
    (base : Runs machine (SearchEffects.HookFlow.term a) start (.object i) t)
    (index : SearchScripts.Property.eval (SearchEffects.project t) key = some k)
    (rhs : Runs machine (SearchEffects.HookFlow.term b) t v ready)
    (found : search ready i k ready.nodes.length =
      some (some ⟨owner,.accessor getter (some setter) en conf⟩))
    (name : String) (known : SetterScripts.resolve setter entries = some name)
    (localName : (SearchEffects.lookup ready name).isSome = true) :
    let after := SetterScripts.commit ready setter (.object i) v name
    SearchEffects.lookup after name = some v ∧
      after.extra.calls = (setter,.object i) :: ready.extra.calls ∧ after.nodes = ready.nodes ∧
      (Runs machine (body entries self (.simple ⟨xs ++ .write a key b :: ys,result⟩)) h out u ↔
       Runs machine (body entries self (.simple ⟨ys,result⟩)) after out u) := by
  let after := SetterScripts.commit ready setter (.object i) v name
  have head : Runs machine (action entries (.write a key b)) start (.normal ()) after :=
    written.mpr ⟨_,_,_,_,_,base,index,rhs,
      stored.mpr (SetterScripts.registered found known localName v).2,rfl⟩
  obtain ⟨saved,logged,unchanged⟩ := SetterScripts.committed ready setter (.object i) v name
  refine ⟨saved,logged,unchanged,(getter_after past).trans ?_⟩
  rw [runs_iff] at head
  rw [runs_iff,body,Flow.ObjectEffect.next,sequence,actions,Flow.ObjectEffect.next,sequence,head]
  rw [runs_iff,body,Flow.ObjectEffect.next,sequence]
  rfl

theorem throws {a fault}
    (past : Runs machine (actions entries xs) h (.normal ()) t)
    (failed : Runs machine (action entries a) t (.throwValue fault) u) :
    Runs machine (body entries self (.simple ⟨xs ++ a :: ys,result⟩)) h (.throwValue fault) u := by
  apply (getter_after past).mpr
  rw [runs_iff] at failed
  rw [runs_iff,body,Flow.ObjectEffect.next,sequence,actions,Flow.ObjectEffect.next,sequence,failed]
  rfl

end JsProof.JSCert.Registered.ArraySetterVM
