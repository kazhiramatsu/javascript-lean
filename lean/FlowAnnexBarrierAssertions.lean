import FlowAnnexEvalAction
import Test262AnnexBarrierAssertions

/-!
Here the realm projection has no inherited f. An absent global own
descriptor must still be distinguished from a data slot containing
undefined. Probe GetValue and typeof separately. Regular comparisons
read the selected slot, perform the requested operation, and count once.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexBarrierComposition
open Objects Flow.Linear AnnexBarrier
open AnnexEval (State Home V Form Block)
open GeneratorMeta (num key str ascii)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {home : Home} {path : List Layer} {x : AnnexEval.Name} {form : Form}
  {block : Block} {s t : State} {v : V} {strict : Bool}


open AnnexEvalComposition (count compare compare_eq)
variable {op : Operation} {r : Resolution} {a : Assertion} {xs ys : List Assertion}

def checkLocal : Home → Code State Bool
  | .global => .done true
  | .caller => .read fun s => .done (s.locals.read .f).isNone

def missing (home : Home) :=
  (checkLocal home).bind fun next =>
    if next then .read fun s => .done (s.globals.own (key "f")).isNone
    else .done false

theorem missing_eq (home : Home) (s : State) :
    effect (missing home) s = some (absent home s,s) := by
  cases home with
  | global => rfl
  | caller =>
    rw [missing,sequence,checkLocal,effect,effect,absent]
    dsimp only [Bind.bind,Option.bind]
    cases (s.locals.read .f).isNone <;> rfl

def unresolved (op : Operation) : Resolution :=
  match op with
  | .value => .referenceError
  | .typeOf => .normal (str "undefined")

def query (home : Home) (op : Operation) :=
  (missing home).bind fun unbound => insist unbound (.done (unresolved op))

theorem query_iff :
    Trace (query home op) s r t ↔ Missing home s ∧ Resolves home s op r ∧ s = t := by
  rw [Trace,trace_iff,query,sequence,missing_eq,← absent_iff]
  dsimp only [Bind.bind,Option.bind]
  cases yes : absent home s with
  | false => exact ⟨(fun h => nomatch h),fun h => nomatch h.1⟩
  | true =>
    have spec : Resolves home s op (unresolved op) := by
      cases op with
      | value => exact .unbound (absent_iff.mp yes)
      | typeOf => exact .typeUnbound (absent_iff.mp yes)
    change some (unresolved op,s) = some (r,t) ↔ _
    rw [Option.some.injEq,Prod.mk.injEq]
    exact ⟨fun h => ⟨rfl,h.1 ▸ spec,h.2⟩,fun h => ⟨spec.unique h.2.1,h.2.2⟩⟩

def inspect (home : Home) : Assertion → Code State Unit
  | .referenceError =>
    (query home .value).bind fun
      | .referenceError => count
      | _ => .blocked "GetValue did not throw"
  | .typeMissing =>
    (query home .typeOf).bind fun
      | .normal x => insist (Properties.same x (str "undefined")) count
      | _ => .blocked "typeof should complete normally"
  | .compare k expected => compare home ⟨.f,k,expected⟩

theorem inspect_eq (home : Home) (a : Assertion) (s : State) :
    store (inspect home a) s = AnnexBarrier.inspect home s a := by
  cases a with
  | compare => exact compare_eq ..
  | referenceError | typeMissing =>
    rw [inspect,store_bind,query,sequence,missing_eq,AnnexBarrier.inspect]
    cases absent home s <;> rfl

theorem inspect_iff :
    Trace (inspect home a) s () t ↔ Holds home s a ∧ t = {s with checked := s.checked+1} := by
  rw [Trace,store_trace,inspect_eq,AnnexBarrier.inspect_iff]

def observe (home : Home) : List Assertion → Code State Unit
  | [] => .done ()
  | a::rest => (inspect home a).bind fun _ => observe home rest

theorem observe_eq (home : Home) (xs : List Assertion) (s : State) :
    store (observe home xs) s = AnnexBarrier.observe home xs s := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    rw [observe,AnnexBarrier.observe]
    exact store_after (inspect_eq ..) ih

theorem observe_iff :
    Trace (observe home xs) s () t ↔ Observes home xs s t := by
  rw [Trace,store_trace,observe_eq,AnnexBarrier.observe_iff]

theorem append :
    Trace (observe home (xs ++ ys)) s () t ↔
      ∃ m, Trace (observe home xs) s () m ∧ Trace (observe home ys) m () t := by
  induction xs generalizing s with
  | nil =>
    constructor
    · exact fun ran => ⟨_,.refl,ran⟩
    · rintro ⟨_,a,b⟩;cases (done_iff.mp a).2;exact b
  | cons a xs ih =>
    rw [List.cons_append,observe,then_iff]
    constructor
    · rintro ⟨u,left,right⟩
      obtain ⟨_,middle,last⟩ := ih.mp right
      exact ⟨_,then_iff.mpr ⟨_,left,middle⟩,last⟩
    · rintro ⟨_,first,last⟩
      obtain ⟨_,left,middle⟩ := then_iff.mp first
      exact ⟨_,left,ih.mpr ⟨_,middle,last⟩⟩

end JsProof.Test262.AnnexBarrierComposition
