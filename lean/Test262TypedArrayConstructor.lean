import Test262TypedArrayConstructorArguments
import Test262TypedArrayConstructorPaths
import Test262TypedArrayRun

/-! A complete accepted program checks the helper and the new expression
against the same immutable method identity. The receiver initialization
precedes argument evaluation. The absence of [[Construct]] is the cause
of TypeError once all actual arguments have been prepared. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayConstructors
open Objects TypedArrayBrands

def Program.select (p : Program) : Option Entry := do
  let first ← p.tested.find none
  let last ← p.constructed.find p.binding
  guard (first.slot = last.slot)
  return first

def check (p : Program) : Bool := !p.expected && p.select.isSome

def Program.initial (p : Program) : Store :=
  match p.binding with
  | none => {}
  | some seed => seed.fresh

inductive EvaluateNew (p : Program) (e : Entry) (start : Nat) :
    Objects.Completion Unit → Nat → Prop where
  | reject :
    p.constructed.find p.binding = some e →
    Initial p.constructed e p.binding →
    Evaluated start p.args actual stop →
    p.initial.constructible (.object e.id) = false →
    ¬ Constructors.Constructible (.method e.method) →
    EvaluateNew p e start .typeError stop

structure Verified (p : Program) (e : Entry) : Prop where
  first : p.tested.find none = some e
  last : p.constructed.find p.binding = some e
  method : e.method ∈ table
  callable : p.initial.callable (.object e.id) = true
  slot : p.initial.constructible (.object e.id) = false
  observed : Constructors.HelperReturns (.method e.method) p.expected
  asserted : Constructors.Probe.asserted .sameValue p.expected
  construction : ∀ n, ∃ stop, EvaluateNew p e n .typeError stop

variable {p : Program} {e : Entry}

theorem select_iff : p.select = some e ↔
    p.tested.find none = some e ∧ p.constructed.find p.binding = some e := by
  constructor
  · intro found
    rw [Program.select] at found
    obtain ⟨first,checked,rest⟩ := Assign.bind_some_iff.mp found
    obtain ⟨last,again,done⟩ := Assign.bind_some_iff.mp rest
    by_cases same : first.slot = last.slot
    · rw [guard,ite_eq_left same] at done
      cases done
      cases address_unique (found_entry checked).1 (found_entry again).1 same
      exact ⟨checked,again⟩
    · rw [guard,ite_eq_right same] at done;cases done
  · rintro ⟨first,last⟩
    rw [Program.select,first]
    dsimp only [Bind.bind,Option.bind]
    rw [last]
    dsimp only [Bind.bind,Option.bind]
    rw [guard,ite_eq_left rfl];rfl

theorem verified_iff : check p = true ↔ ∃ e, Verified p e := by
  constructor
  · intro ok
    rw [check,Bool.and_eq_true] at ok
    cases present : p.select with
    | none => rw [present] at ok;cases ok.2
    | some entry =>
      obtain ⟨first,last⟩ := select_iff.mp present
      obtain ⟨_,callable,absent⟩ := stored_method last p.initial
      have no : p.expected = false := by
        cases valid : p.expected with
        | false => rfl
        | true => rw [valid] at ok;cases ok.1
      refine ⟨entry,first,last,(found_entry first).2.2,callable,absent,?_,?_,?_⟩
      · rw [no];exact Constructors.helper_false _
      · rw [no];exact Constructors.Probe.asserts_false _
      · intro n
        exact ⟨_,.reject last (initialized last) (eval_steps n _) absent (non_constructor _)⟩
  · rintro ⟨entry,ok⟩
    rw [check,Constructors.helper_exact ok.observed,select_iff.mpr ⟨ok.first,ok.last⟩];rfl

theorem Verified.same_method {f : Entry} (a : Verified p e) (b : Verified p f) : e = f :=
  Option.some.inj (a.first.symm.trans b.first)

theorem Verified.construct (ok : Verified p e) (args : List V) (base : V) :
    dispatch p.initial (.object e.id) base args .construct = some (.fail .constructor) := by
  rw [dispatch,ok.slot];rfl

theorem EvaluateNew.result {n stop : Nat} {result : Objects.Completion Unit}
    (done : EvaluateNew p e n result stop) :
    result = .typeError ∧ stop = (evaluate n p.args).2 ∧ n ≤ stop ∧
    (evaluate n p.args).1.length = p.args.length := by
  cases done with
  | reject _ _ steps _ _ =>
    rw [evaluated_iff.mp steps]
    exact ⟨rfl,rfl,steps.monotone,steps.arity⟩

theorem EvaluateNew.unique {n i j : Nat} {x y : Objects.Completion Unit}
    (left : EvaluateNew p e n x i) (right : EvaluateNew p e n y j) : x = y ∧ i = j :=
  ⟨left.result.1.trans right.result.1.symm,left.result.2.1.trans right.result.2.1.symm⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p e stop, Arrow.Lexed strict effective ts ∧ parse ts = some p ∧ Verified p e ∧
    EvaluateNew p e p.initial.next .typeError stop ∧
    stop = (evaluate p.initial.next p.args).2 ∧ p.initial.next ≤ stop

theorem pass {src header body : String} {ts : Arrow.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : Arrow.lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) := by
  obtain ⟨entry,verified⟩ := verified_iff.mp ok
  obtain ⟨stop,done⟩ := verified.construction p.initial.next
  exact ⟨ts,p,entry,stop,Arrow.lexed bind comment tokens strict,parsed,verified,done,
    done.result.2.1,done.result.2.2.1⟩

end JsProof.Test262.TypedArrayConstructors
