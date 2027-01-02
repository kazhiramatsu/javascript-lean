import FlowFunctionReturnFrame

/-!
Compiler operations over the ordinary heap. The fixed reject callback never
mutates the heap on a successful read. Setter failure blocks a supported
program. Constructor exceptions remain ordinary completion data.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionReturnComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Object ObjectId Heap Calls Key)
open Values (Text)
open GeneratorMeta (V num key str flag)
open FunctionReturn (World State Frame Closure Mode Env enter reject setup readAt putAt)
variable {A B : Type} {h t u : World} {i j : ObjectId} {x y : V}
  {strict : Bool} {p : FunctionReturn.Program}
open EvalBaseComposition (fresh fresh_eq Models Compiled)
open FunctionNew.Base (Body returned)
open FunctionNewComposition (ordinary ordinary_eq contains contains_eq)
variable {source : Body State} {impl : Compiled State}

def read (i : ObjectId) (name : String) : Code World V :=
  FunctionNewComposition.read FunctionReturn.reject i (key name) 4

theorem read_eq (i name) (h : World) :
    effect (read i name) h = (readAt h i name).map (fun v => (v,h)) := by
  rw [read,FunctionNewComposition.read,sequence,AnnexIteration.read_eq,readAt,Objects.get]
  cases Objects.search h i (key name) 4 with
  | none => rfl
  | some v =>
    cases v with
    | none => rfl
    | some o =>
      dsimp only [Option.map]
      cases o.descriptor with
      | data => rfl
      | accessor getter _ _ _ => cases getter <;> rfl

def put (i : ObjectId) (name : String) (v : V) : Code World Unit :=
  FunctionNewComposition.put FunctionReturn.reject i (key name) v 4

theorem put_eq (i name v) (h : World) : store (put i name v) h = putAt h i name v := by
  have eq : ∀ t, Flow.Runs machine (put i name v) h () t ↔ putAt h i name v = some t :=
    fun _ => Flow.VM.execution_iff.symm.trans
      (FunctionNewComposition.put_iff.trans FunctionReturn.putAt_iff.symm)
  rw [store,saved_eq h eq]
  cases putAt h i name v <;> rfl

def declare (name : String) (c : Closure) : Code World ObjectId :=
  (ordinary name c.code.names.length).bind fun i => .read fun h =>
    .write {h with extra := {h.extra with functions := (i,c)::h.extra.functions}} (.done i)

theorem declare_eq (name c h) :
    effect (declare name c) h = some (FunctionReturn.declare h name c) := rfl

theorem registered {name c} (ok : Trace (declare name c) h i t) :
    FunctionReturn.bodyAt i t.extra.functions = some c ∧ t.extra.globals = h.extra.globals ∧
      ∀ j, j ≠ i → FunctionReturn.bodyAt j t.extra.functions = FunctionReturn.bodyAt j h.extra.functions := by
  have eq := Option.some.inj ((declare_eq name c h).symm.trans (trace_iff.mp ok))
  have a := FunctionReturn.fresh_body h name c
  have b := FunctionReturn.existing_body h name c
  rw [eq] at a b
  exact ⟨a.1,a.2,b⟩

def create (impl : Compiled State) := EvalBaseComposition.construct FunctionReturn.reject impl 0 5 1

theorem create_eq (m : Models source impl) (h : World) :
    effect (create impl) h = FunctionReturn.create h source :=
  EvalBaseComposition.construct_eq m ..

abbrev Statement := Code World (TryFlow.Result V)

def result (body : ObjectId → Statement) : Compiled State := fun i =>
  (ReturnFlowComposition.invoke .undef (body i)).bind fun r => .done (FunctionNew.Base.discharge r)

theorem result_eq {a : ObjectId → TryFlow.Action World V} {body : ObjectId → Statement}
    (m : ∀ i h, effect (body i) h = a i h) : Models (returned a) (result body) := by
  intro i h
  rw [result,sequence,ReturnFlowComposition.invoke_eq (m i),returned]; rfl

def answer (x : Code World A) (h : World) := (effect x h).map Prod.fst

theorem answer_iff {a : Code World A} {v} : answer a h = some v ↔ ∃ t, Trace a h v t := by
  rw [answer]
  constructor
  · cases e : effect a h with
    | none => intro err; cases err
    | some z => intro ok; cases ok; exact ⟨_,trace_iff.mpr e⟩
  · rintro ⟨_,ok⟩; rw [trace_iff.mp ok]; rfl

theorem after (a : Code World A) (k : A → Code World B) (h : World) :
    answer (a.bind k) h = (effect a h >>= fun z => answer (k z.1) z.2) := by
  rw [answer,sequence]; cases effect a h <;> rfl

theorem access {a : Code World A} {v : Option A} (eq : effect a h = v.map (fun r => (r,h)))
    (k : A → Code World B) : effect (a.bind k) h = (v >>= fun r => effect (k r) h) := by
  rw [sequence,eq]; cases v <;> rfl

theorem peeking {a : Code World A} {v : Option A} (eq : effect a h = v.map (fun r => (r,h)))
    (k : A → Code World B) : answer (a.bind k) h = (v >>= fun r => answer (k r) h) := by
  rw [after,eq]; cases v <;> rfl

theorem seeing {a : Code World A} {v : Option A} (eq : effect a h = v.map (fun r => (r,h))) :
    answer a h = v := by
  rw [answer,eq]; cases v <;> rfl

end JsProof.Test262.FunctionReturnComposition
