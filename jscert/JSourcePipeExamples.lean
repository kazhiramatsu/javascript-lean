import JSourcePipeBridge

/-! A value-sensitive order check. Resetting true produces false.
Reversing the stages produces true, and reusing the original undefined
input instead of forwarding true would give the wrong answer.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Pipe
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {ps qs : List Package} {p : Package} {i j n : Nat}
  {m : Flow.Module} {cs : Flow.Contracts} {subject v : Flow.Val}
variable {cfg : Input} {st mid post : St} {caller : Ctx} {recv : E .t_value}
  {fn : Ref} {fns : List Ref} {s t u : T} {out : E .t_out}
  {x y z : Flow.Val} {after : St} {more : List Ref}

def receiver := F.value_prim_1 F.undef_0

theorem receiver_valid : Invariant.Value F.state_initial_0.val receiver.val := by
  rw [receiver,Catch.undefined_value]
  exact .primitive .undef

def Reports (cfg : Input) (texts : List String) (x y : Flow.Val) :=
  ∃ ps, parse texts = some ps ∧
    (∃ t, Launch cfg Binding.caller receiver F.state_initial_0 ps x t y) ∧
    ∀ s, Flow.Runs (Flow.guarded (functions 0 ps) (contracts 0 ps))
      (program (functions 0 ps) .undef 0 ps.length x) s (.ok y) s

theorem reports_iff (cfg : Input) (ps : List Package)
    (live : Invariant.Value F.state_initial_0.val (.val x)) :
    Reports cfg (ps.map Package.text) x y ↔ y = apply ps x := by
  have parsed := (parse_iff _ ps).mpr rfl
  obtain ⟨_,_,_,⟨_,_,_,session⟩,_⟩ := from_sources cfg parsed receiver_valid live
  constructor
  · rintro ⟨qs,got,⟨_,ran⟩,_⟩
    have eq := Option.some.inj (got.symm.trans parsed)
    subst qs
    exact ((session.iff _ _ _).mp ran).2
  · rintro rfl
    exact ⟨ps,parsed,⟨_,(session.iff _ _ _).mpr ⟨rfl,rfl⟩⟩,Linked.run (linked ps) .undef x⟩

def produce : Package :=
  ⟨"export function run(x) { x = true; return x; }",[.write true],by kernel_rfl⟩

def reset : Package := ⟨Param.example,[.reset true],Param.parsed⟩

def keep : Package := ⟨"export function run(x) { return x; }",[],Param.identity⟩

theorem forward (cfg : Input) (y : Flow.Val) :
    Reports cfg [produce.text,reset.text] .undef y ↔ y = Flow.flag false :=
  reports_iff cfg [produce,reset] (.primitive .undef)

theorem reverse (cfg : Input) (y : Flow.Val) :
    Reports cfg [reset.text,produce.text] .undef y ↔ y = Flow.flag true :=
  reports_iff cfg [reset,produce] (.primitive .undef)

theorem forwarded (cfg : Input) :
    Reports cfg [produce.text,reset.text] .undef (Flow.flag false) ∧
    Reports cfg [reset.text] .undef .undef ∧
    ¬ Reports cfg [produce.text,reset.text] .undef .undef := by
  refine ⟨(forward _ _).mpr rfl,(reports_iff cfg [reset] (.primitive .undef)).mpr rfl,?_⟩
  intro eq
  cases (forward _ _).mp eq

theorem distinguish (cfg : Input) :
    ¬ ∃ y, Reports cfg [produce.text,reset.text] .undef y ∧
      Reports cfg [reset.text,produce.text] .undef y := by
  rintro ⟨y,first,second⟩
  cases ((forward cfg y).mp first).symm.trans ((reverse cfg y).mp second)

theorem identity_object (cfg : Input) (y : Flow.Val) :
    Reports cfg [keep.text,keep.text,keep.text] (.object 21) y ↔ y = .object 21 :=
  reports_iff cfg [keep,keep,keep] (.object (initial_typed_state.builtin (by decide +kernel)))

theorem rejected :
    parse [produce.text,"export function run(x) { for (; x; x = true) { } return x; }",keep.text] = none :=
  rejects (.tail _ (.head _)) Param.potential_spin

end JsProof.JSCert.Source.Pipe

#print axioms JsProof.JSCert.Source.Pipe.receiver_valid
#print axioms JsProof.JSCert.Source.Pipe.reports_iff
#print axioms JsProof.JSCert.Source.Pipe.forward
#print axioms JsProof.JSCert.Source.Pipe.reverse
#print axioms JsProof.JSCert.Source.Pipe.forwarded
#print axioms JsProof.JSCert.Source.Pipe.distinguish
#print axioms JsProof.JSCert.Source.Pipe.identity_object
#print axioms JsProof.JSCert.Source.Pipe.rejected
