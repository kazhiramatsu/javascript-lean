import FlowClassSlotAllocate

/-! Setup separates installation of callee and iterator identities,
    binding initialization, hoisting, and construction of the alias list.
    The map switch is independent of strictness at subsequent statements. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArgumentScripts.MapFlow
open Objects DescriptorScripts
open Flow.Linear (effect machine sequence fetch insist emit)
open Flow.Linear.Commands (receipt)
open Flow (Runs)

def install (unmapped : Bool) (i : ObjectId) : Code Unit :=
  .read fun h => match h.node i with
  | none => .done ()
  | some o =>
    (emit fun s : Store => s.allocate { normalObject with extensible := !unmapped }).bind fun f =>
    (emit fun s : Store => s.allocate normalObject).bind fun iter =>
    let first := o.put calleeKey (calleeDescriptor unmapped f)
    let obj := first.put (.symbol 0) (.data (.object iter) true false true)
    .read fun u =>
    .write (u.setNode i obj) <|
    .read fun s =>
    .write {s with extra := {s.extra with
      functions := (f,.opaqueFunction) :: (iter,.opaqueFunction) :: s.extra.functions
      arrayValues := some iter}} (.done ())

theorem install_effect (unmapped i h) :
    effect (install unmapped i) h = some ((),installMethods unmapped h i) := by
  rw [install,effect,installMethods]
  cases h.node i <;> rfl

def params : List String → List V → Code Unit
  | [],_ => .done ()
  | x :: xs,vs => .read fun h =>
    .write (bindName h x (vs.head?.getD .undef)) (params xs vs.tail)

theorem params_effect (names vs h) :
    effect (params names vs) h = some ((),parameters h names vs) := by
  induction names generalizing vs h with
  | nil => rfl
  | cons x xs ih => exact ih vs.tail (bindName h x (vs.head?.getD .undef))

def hoist : List Statement → Code Unit
  | [] => .done ()
  | s::ss => .read fun h => .write (declared h s) (hoist ss)

theorem hoist_effect (ss h) :
    effect (hoist ss) h = some ((),ss.foldl declared h) := by
  induction ss generalizing h with
  | nil => rfl
  | cons s ss ih => exact ih (declared h s)

def links : Nat → List String → List V → Code (List Link)
  | i,x::xs,_::vs => (links (i+1) xs vs).bind fun tail => .done (⟨x,i⟩::tail)
  | _,_,_ => .done []

theorem links_effect (i names vs h) :
    effect (links i names vs) h = some (aliases i names vs,h) := by
  induction names generalizing vs i with
  | nil => cases vs <;> rfl
  | cons x xs ih =>
    cases vs with
    | nil => rfl
    | cons v vs => rw [links,sequence,ih]; rfl

def prepare (unmapped : Bool) (p : Program) (vs : List V) (i : ObjectId) : Code Focus :=
  (install unmapped i).bind fun _ =>
  .read fun h => .write (bindName h "arguments" (.object i)) <|
  (params p.params vs).bind fun _ =>
  (hoist p.body).bind fun _ =>
  if unmapped then .done (i,[]) else
    (links 0 p.params vs).bind fun ls => .done (i,ls)

def pair (m : Frame) : Focus × Store := (focus m,m.heap)

theorem prepare_effect (unmapped p vs i h) :
    effect (prepare unmapped p vs i) h = some (pair (setup unmapped p vs h i)) := by
  rw [prepare,sequence,install_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [effect,effect,sequence,params_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,hoist_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  cases unmapped with
  | true => rfl
  | false =>
    rw [ite_eq_right (by exact fun eq => nomatch eq),sequence,links_effect]
    rfl

theorem unpack {cmd : Code Focus} {h m}
    (eq : effect cmd h = some (pair m)) {n} : Move cmd h n ↔ n = m := by
  rw [Move,Flow.Linear.runs_iff,eq]
  constructor
  · intro heq
    cases m; cases n; cases heq; rfl
  · rintro rfl; rfl

end JsProof.Test262.ArgumentScripts.MapFlow
