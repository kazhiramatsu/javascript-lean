import Test262DecoratorGroupsApply

/-!
Decoration and method installation. Calling the decorators of one
method precedes creation of its property. Neither a field nor a class
decorator creates a field during this phase.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DecoratorGroups
open JsProof.Objects
open JsProof.Values (Datum Text)
open Classes (Store)

structure Batch where
  subject : Target
  ds : List Saved
  deriving Repr

def Batch.calls (b : Batch) := b.ds.reverse.map (invoke b.subject)

def installTarget (k : Class) (w : World) : Target → Option World
  | .method s id => w.install (if s then k.ctor else k.proto) (key "method")
      (ClassDefinition.method id)
  | .field _ | .constructor _ => some w

def process (k : Class) : World → List Batch → Option (List Call × World)
  | w,[] => some ([],w)
  | w,b::bs => do
    let (subject,history) ← applyList w b.subject b.ds
    let t ← installTarget k w subject
    let (later,v) ← process k t bs
    some (history ++ later,v)

inductive Processed (k : Class) : World → List Batch → List Call → World → Prop where
  | done : Processed k w [] [] w
  | next {b : Batch} :
      Called w b.subject b.ds.reverse log →
      installTarget k w b.subject = some t →
      Processed k t bs later v →
      Processed k w (b::bs) (log ++ later) v

theorem Processed.run (ok : Processed k w bs history u) :
    process k w bs = some (history,u) := by
  induction ok with
  | done => rfl
  | @next w log t bs later v b applied stored _ ih =>
    rw [process,show applyList w b.subject b.ds = some (b.subject,log) from applied.run]
    change (do
      let t ← installTarget k w b.subject
      let (later,v) ← process k t bs
      some (log ++ later,v)) = _
    rw [stored]
    change (do
      let (later,v) ← process k t bs
      some (log ++ later,v)) = _
    rw [ih]
    rfl

theorem process_iff {k w bs history u} :
    process k w bs = some (history,u) ↔ Processed k w bs history u := by
  refine ⟨?_,Processed.run⟩
  induction bs generalizing w history u with
  | nil => intro h; cases h; exact .done
  | cons b bs ih =>
    intro h
    rw [process] at h
    cases a : applyList w b.subject b.ds with
    | none => rw [a] at h; cases h
    | some pair =>
      obtain ⟨x,log⟩ := pair
      obtain ⟨rfl',valid⟩ := dispatch_iff.mp a
      subst x
      rw [a] at h
      change (do
        let t ← installTarget k w b.subject
        let (later,v) ← process k t bs
        some (log ++ later,v)) = _ at h
      cases s : installTarget k w b.subject with
      | none => rw [s] at h; cases h
      | some t =>
        rw [s] at h
        change (do
          let (later,v) ← process k t bs
          some (log ++ later,v)) = _ at h
        cases r : process k t bs with
        | none => rw [r] at h; cases h
        | some rest =>
          obtain ⟨later,v⟩ := rest
          rw [r] at h
          cases h
          exact .next valid s (ih r)

def logFor : List Batch → List Call
  | [] => []
  | b::bs => b.calls ++ logFor bs

theorem Processed.trace (ok : Processed k w bs history u) :
    history = logFor bs := by
  induction ok with
  | done => rfl
  | next h _ _ ih =>
    rw [h.trace,ih]
    rfl

theorem method_step {k : Class} {w : World} {s id bs ds history v}
    (ok : Processed k w (⟨.method s id,ds⟩ :: bs) history v) :
    ∃ t first rest, history = first ++ rest ∧ Called w (.method s id) ds.reverse first ∧
      ClassDefinition.Defined w.heap (if s then k.ctor else k.proto) (key "method")
        (.data (.object id) true false true) t.heap ∧ Processed k t bs rest v := by
  cases ok with
  | next calls store more => exact ⟨_,_,_,rfl,calls,installed store,more⟩

end JsProof.Test262.DecoratorGroups
