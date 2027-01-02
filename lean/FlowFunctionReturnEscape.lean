import FlowFunctionReturnOverride

/-!
Creating and calling a function returned from a constructor. The declaration
is hoisted while expression and dynamic construction follow the first
receiver write. The dynamic case verifies Function.prototype and increments
the build counter before allocating the new function.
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

open FunctionReturn.Escape (Maker)

def make (f : Frame) (k : Maker) : Code World ObjectId :=
  let emit : Code World ObjectId := declare k.label (k.body f)
  match k with
  | .dynamic =>
    (read 3 "prototype").bind fun
    | .object 1 => .read fun h =>
      .write {h with extra := {h.extra with builds := h.extra.builds + 1}} emit
    | _ => .blocked "unexpected Function prototype"
  | _ => emit

theorem make_eq (f k h) : effect (make f k) h = FunctionReturn.Escape.make f k h := by
  cases k with
  | dynamic =>
    rw [make,access (read_eq ..),FunctionReturn.Escape.make]
    cases readAt h 3 "prototype" with
    | none => rfl
    | some v =>
      cases v with
      | object i => match i with | 0 | 1 | _+2 => rfl
      | _ => rfl
  | _ => rfl

def save (f : Frame) (i : ObjectId) : Code World Unit :=
  fetch (f.get "arg1") (put i "first")

theorem save_eq (f i h) :
    store (save f i) h = (do putAt h i "first" (← f.get "arg1")) := by
  rw [save,store_fetch]
  apply continue_eq; intro v; exact put_eq ..

def prepare (f : Frame) (k : Maker) (i : ObjectId) : Code World ObjectId :=
  if k.before then
    (make f k).bind fun j => (save f i).bind fun _ => .done j
  else (save f i).bind fun _ => make f k

theorem prepare_eq (f k i h) : effect (prepare f k i) h =
    (if k.before then do
      let (j,t) ← FunctionReturn.Escape.make f k h
      pure (j,← putAt t i "first" (← f.get "arg1"))
    else do
      let t ← putAt h i "first" (← f.get "arg1")
      FunctionReturn.Escape.make f k t) := by
  unfold prepare
  split
  · rw [sequence,make_eq]
    apply continue_eq
    rintro ⟨j,t⟩
    dsimp only
    rw [resume,save_eq]
    cases f.get "arg1" <;> rfl
  · rw [resume,save_eq]
    cases f.get "arg1" with
    | none => rfl
    | some v =>
      dsimp only [Bind.bind,Option.bind]
      apply continue_eq; intro t; exact make_eq ..

def exportFunction (f : Frame) (k : Maker) (i : ObjectId) : Statement :=
  (prepare f k i).bind fun j =>
    let g := f.assign "__gunc" (.object j)
    fetch (g.get "__gunc") fun
    | .object fnId => fetch (g.get "arg2") fun arg =>
        (put fnId "prop" arg).bind fun _ =>
          fetch (g.get "__gunc") fun v => .done (.returned v)
    | _ => .blocked "callee identity"

def escape (strict : Bool) (k : Maker) (x y : V) :=
  result (exportFunction (enter strict ["arg1","arg2"] [x,y]) k)

theorem delay {C : Type} (v : Option A) (k : A → Option B) (m : B → Option C) :
    ((v >>= k) >>= m) = (v >>= fun a => k a >>= m) := by cases v <;> rfl

theorem return_eq (x : A) (k : A → Option B) :
    (pure x >>= k) = k x := rfl

theorem escape_eq (strict k x y) :
    Models (FunctionReturn.Escape.body strict k x y) (escape strict k x y) := by
  apply result_eq
  intro i h
  rw [exportFunction,sequence,prepare_eq]
  dsimp only
  split
  · rw [delay]; apply continue_eq; rintro ⟨j,t⟩
    dsimp only
    rw [delay]; apply continue_eq; intro arg
    rw [delay]; apply continue_eq; intro u
    rw [return_eq,return_eq]; dsimp only
    apply lookup_eq; intro value
    cases value with
    | object id =>
      apply lookup_eq; intro v
      rw [resume,put_eq]
      apply continue_eq; intro z
      exact Flow.Linear.lookup _ _ _
    | _ => rfl
  · rw [delay]; apply continue_eq; intro arg
    rw [delay]; apply continue_eq; intro t
    apply continue_eq; rintro ⟨j,u⟩
    dsimp only
    apply lookup_eq; intro value
    cases value with
    | object id =>
      apply lookup_eq; intro v
      rw [resume,put_eq]
      apply continue_eq; intro z
      exact Flow.Linear.lookup _ _ _
    | _ => rfl

def runExport (strict : Bool) (k : Maker) (x y arg : V) : Code World (List V) :=
  inspect (escape strict k x y) fun i =>
    (read i "first").bind fun a => (read i "prop").bind fun b =>
      (invoke i [arg]).bind fun c => .done [a,b,c]

theorem runExport_eq (strict k x y arg) :
    answer (runExport strict k x y arg) (setup "__func" 2) =
      FunctionReturn.Escape.observe strict k x y arg := by
  rw [runExport,inspect_eq (escape_eq strict k x y),FunctionReturn.Escape.observe]
  apply continue_eq
  rintro ⟨r,t⟩
  cases r with
  | normal v =>
    cases v with
    | object i =>
      dsimp only
      rw [peeking (read_eq ..)]
      apply continue_eq; intro first
      rw [peeking (read_eq ..)]
      apply continue_eq; intro second
      rw [peeking (invoke_eq ..)]; rfl
    | _ => rfl
  | _ => rfl

end JsProof.Test262.FunctionReturnComposition
