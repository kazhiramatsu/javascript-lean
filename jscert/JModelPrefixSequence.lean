import JModelPrefixCompare

/-!
Collect the answer to every source assertion in order. The reject
policy supplies one list of exact answers which all other policies
must reproduce, including repeated calls with the same arguments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.NumberPrefix
open Test262 Test262.NumericPrefix
open Values (Number Text Datum)
open Objects (Heap)
open Flow (Plan Runs System)
variable {S Q R : Type} {ops : Objects.Strings.Ops S} {sys : System (Heap S) Q R}
  {h t : Heap S} {p : Policy} {n : Number} {e : Expected} {q : Probe}
  {qs : List Probe} {ys : List Number}

inductive Answers (p : Policy) : List Probe → List Number → Prop where
  | nil : Answers p [] []
  | cons {q : Probe} {n : Number} {qs : List Probe} {ys : List Number} :
      Answer p q n → Answers p qs ys → Answers p (q::qs) (n::ys)

def runAll (ops : Objects.Strings.Ops S) (p : Policy) :
    List Probe → Plan (Heap S) Q R (List Number)
  | [] => .done []
  | q::qs => (compare ops p q).bind fun n => (runAll ops p qs).bind fun ys => .done (n::ys)

theorem all_iff (same : ops.codec = flat.codec) :
    Runs sys (runAll ops p qs) h ys t ↔ Answers p qs ys ∧ h = t := by
  induction qs generalizing ys with
  | nil =>
    constructor
    · intro ok
      cases ok
      exact ⟨.nil,rfl⟩
    · rintro ⟨ok,rfl⟩
      cases ok
      exact .done
  | cons q qs ih =>
    rw [runAll,Runs.bind_iff]
    constructor
    · rintro ⟨n,u,one,rest⟩
      obtain ⟨answer,rfl⟩ := (compare_iff same).mp one
      obtain ⟨_,_,all,done⟩ := Runs.bind_iff.mp rest
      cases done
      obtain ⟨tail,rfl⟩ := ih.mp all
      exact ⟨.cons answer tail,rfl⟩
    · rintro ⟨ok,rfl⟩
      cases ok with
      | cons first last =>
        exact ⟨_,_,(compare_iff same).mpr ⟨first,rfl⟩,
          Runs.bind_iff.mpr ⟨_,_,ih.mpr ⟨last,rfl⟩,.done⟩⟩

theorem Answers.every (ok : Answers NumericPrefix.reject qs ys) (p : Policy) : Answers p qs ys := by
  induction ok with
  | nil => exact .nil
  | cons first _ ih => exact .cons (universal first p) ih

theorem Answers.at (ok : Answers p qs ys) (mem : q ∈ qs) : q.Effect p := by
  induction ok with
  | nil => cases mem
  | cons first _ ih =>
    cases mem with
    | head => exact ⟨_,first⟩
    | tail _ rest => exact ih rest

theorem collect (ok : ∀ q ∈ qs, q.Effect p) : ∃ ys, Answers p qs ys := by
  induction qs with
  | nil => exact ⟨[],.nil⟩
  | cons q qs ih =>
    obtain ⟨n,left,right⟩ := ok q (.head _)
    obtain ⟨ys,last⟩ := ih (fun x mem => ok x (.tail _ mem))
    exact ⟨n::ys,.cons ⟨left,right⟩ last⟩

end JsProof.JSCert.Registered.NumberPrefix
