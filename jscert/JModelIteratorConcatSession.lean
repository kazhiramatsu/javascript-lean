import JModelIteratorConcatResume
import JModelIteratorReceipt
import Test262IteratorConcat

/-!
The script realm has one current helper. Before allocating it we capture the iterable methods and check the resulting callback store. Each later request validates the method selected on this same helper.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.ConcatClient
open Test262 Objects
open GeneratorMeta (V)
open IteratorPlan (Binding staticRead)
open IteratorTrace (Memory Response data root setLocal localValue helperProto reserve)
open IteratorBox.Driver (Actions core byRequest property)
open IteratorConcat (Session State Query Command Destiny Target)
open Iteration.Helper (Request phase)
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch
  isolate isolate_eq update update_eq)

def begin (a : Actions) (args : List V) : Code Memory Session :=
  .read fun h => insist (IteratorConcat.installed h) <|
    (ConcatPlan.prepare (core a) Symbols.Constant.iterator.id args).bind fun
      | .normal pending => .read fun t => insist (!(data t).invalid) <|
        let (i,u) := t.allocate {prototype := some helperProto}
        .write (phase u .suspendedStart) (.done ⟨i,pending⟩)
      | _ => .blocked "expected successful iterator creation"

theorem begin_eq (a : Actions) (args : List V) (h : Memory) :
    effect (begin a args) h = IteratorConcat.begin a h args := by
  rw [begin,effect,Flow.Linear.test,IteratorConcat.begin]
  apply continue_eq
  rintro ⟨⟩
  rw [sequence,ConcatPlan.prepare_eq]
  apply continue_eq
  rintro ⟨r,t⟩
  cases r with
  | normal is =>
    dsimp only
    rw [effect,Flow.Linear.test]
    rfl
  | _ => rfl

def ask (a : Actions) (s : Session) (q : Request) :
    Code Memory (Session × Objects.Completion V) :=
  .read fun h =>
    insist (decide (staticRead h s.id (property q) = some (.object (byRequest q)))) <|
    (ConcatPlan.resume (core a) root s.pending q).bind fun r =>
      .read fun t => insist (!(data t).invalid) (.done (⟨s.id,r.1⟩,r.2))

theorem ask_eq (a : Actions) (s : Session) (q : Request) (h : Memory) :
    effect (ask a s q) h = (IteratorConcat.ask a s h q).map ConcatPlan.pack := by
  rw [ask,effect,Flow.Linear.test,IteratorConcat.ask]
  apply ConcatPlan.bind_map
  rintro ⟨⟩
  rw [sequence,ConcatPlan.resume_eq]
  cases Iteration.Concat.resume (core a) root s.pending h q with
  | none => rfl
  | some z =>
    obtain ⟨is,exit,t⟩ := z
    dsimp only [Option.map,Option.bind_eq_bind,Option.bind,effect,ConcatPlan.pack]
    cases (data t).invalid <;> rfl

variable {a b : Actions} {s u v : Session} {args : List V}
  {h t z : Memory} {q : Request} {x y : Objects.Completion V}

theorem begin_iff :
    Ends (begin a args) h s t ↔ IteratorConcat.begin a h args = some (s,t) := by
  rw [relation,Flow.Linear.runs_iff,begin_eq]

theorem ask_iff :
    Ends (ask a s q) h (u,x) t ↔ IteratorConcat.ask a s h q = some (u,x,t) := by
  rw [relation,Flow.Linear.runs_iff,ask_eq,ConcatPlan.packed]

theorem after_return (closed : Ends (ask a s .leave) h (u,x) t)
    (free : h.extra.phase ≠ .executing) (next : Ends (ask b u q) t (v,y) z) :
    v.pending = [] ∧ z.extra.phase = .completed ∧ data z = data t ∧
      ∃ i, y = .normal (.object i) ∧ IteratorResult.Created t root .undef true i z :=
  IteratorConcat.after_return (IteratorConcat.asked (ask_iff.mp closed)) free
    (IteratorConcat.asked (ask_iff.mp next))

end JsProof.JSCert.Registered.ConcatClient
