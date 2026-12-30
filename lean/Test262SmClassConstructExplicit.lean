import Test262SmClassConstructBody

/-!
The public, replaceable constructor property and the class binding used by new can point to different functions. Check both references in the same heap. Each trial resets and observes its flag, then passes the resulting heap to the next trial.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassConstruct
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SmSuperSpread (cls)

open SmSuperDispatch (number)

open Objects.Iteration
open SmClassMembers (Entry Constructor Definition Body Defined define define_iff dataFn dataFn_iff held same endCheck)


def masked (d : Definition) := d.entries.any (fun e => e.name == "constructor" && !e.shared)
def visibleField (d : Definition) (p : Nat) := if masked d then p+2 else p+1

def act (h : Store) (q : Trial) : Option Store := do
  let u ← assign h false
  let s ← define u q.name q.layout
  let p := u.nodes.length
  guard (SmSuperSpread.method s.heap p (key "constructor") (visibleField q.layout p))
  guard (SmSuperSpread.method s.heap (p+1) (key "prototype") p)
  let (.normal (.object _),t) ← FunctionNew.Base.construct deny (body q) 0 (p+1)
    s.heap.nodes.length s.heap | none
  guard (SmSuperOnce.observe t cell slot (flag q.expected))
  pure t

structure Acted (h : Store) (q : Trial) (t : Store) : Prop where
  effect : ∃ u s x, Assigned h false u ∧ Defined u q.name q.layout s ∧
    let p := u.nodes.length
    Indexed.read s.heap p (key "constructor") = some (.object (visibleField q.layout p)) ∧
    Indexed.read s.heap (p+1) (key "prototype") = some (.object p) ∧
    Built q s.heap (p+1) x t ∧ SmSuperOnce.Observed t cell slot (flag q.expected)

theorem act_iff {h q t} : act h q = some t ↔ Acted h q t := by
  constructor
  · intro ok
    obtain ⟨u,reset,a⟩ := unpack ok
    obtain ⟨s,made,b⟩ := unpack a
    obtain ⟨_,field,c⟩ := unpack b
    obtain ⟨_,link,d⟩ := unpack c
    obtain ⟨⟨out,r⟩,built,e⟩ := unpack d
    cases out with
    | normal v =>
      cases v with
      | object x =>
        obtain ⟨_,probe,done⟩ := unpack e
        cases done
        exact ⟨u,s,x,assign_iff.mp reset,define_iff.mp made,
          SmSuperSpread.method_iff.mp (guarded field),SmSuperSpread.method_iff.mp (guarded link),
          FunctionNew.Base.construct_iff.mp built,SmSuperOnce.observed_iff.mp (guarded probe)⟩
      | _ => cases e
    | _ => cases e
  · rintro ⟨u,s,x,reset,made,field,link,built,probe⟩
    exact repack (assign_iff.mpr reset) (repack (define_iff.mpr made)
      (repack (held (SmSuperSpread.method_iff.mpr field))
      (repack (held (SmSuperSpread.method_iff.mpr link))
      (repack (FunctionNew.Base.construct_iff.mpr built)
      (repack (held (SmSuperOnce.observed_iff.mpr probe)) rfl)))))

theorem Acted.disjoint {h q t} (ok : Acted h q t) (over : masked q.layout = true) :
    ∃ s p x, Get deny s p (key "constructor") (.object p) s.nodes.length
        (.normal (.object (p+2)),s) ∧
      Get deny s (p+1) (key "prototype") (.object (p+1)) s.nodes.length
        (.normal (.object p),s) ∧
      Built q s (p+1) x t ∧ p+1 ≠ p+2 := by
  obtain ⟨u,s,x,_,_,field,link,built,_⟩ := ok.effect
  unfold visibleField at field
  rw [ite_eq_left over] at field
  exact ⟨s.heap,u.nodes.length,x,Indexed.get_data field deny,Indexed.get_data link deny,
    built,Nat.ne_of_lt (Nat.lt_succ_self _)⟩

def sequence (h : Store) : List Trial → Option Store
  | [] => some h
  | q::qs => do sequence (← act h q) qs

inductive Sequence : Store → List Trial → Store → Prop
  | nil : Sequence h [] h
  | next : Acted h q t → Sequence t qs z → Sequence h (q::qs) z

theorem sequence_iff {h qs z} : sequence h qs = some z ↔ Sequence h qs z := by
  constructor
  · induction qs generalizing h with
    | nil => intro ok;cases ok;exact .nil
    | cons q qs ih =>
      intro ok
      obtain ⟨_,step,rest⟩ := unpack ok
      exact .next (act_iff.mp step) (ih rest)
  · intro ok
    induction ok with
    | nil => rfl
    | next run _ ih => exact repack (act_iff.mpr run) ih

end JsProof.Test262.SmClassConstruct
