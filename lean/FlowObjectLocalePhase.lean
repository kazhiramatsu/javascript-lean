import FlowObjectLocalePatch
import FlowObjectLocaleInput

/-! Evaluate the assertion operands from left to right. The helper
runs its trial in the heap where the trial function has been allocated.
A rejected method call can be caught, but invalid dispatch cannot pass. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectLocaleComposition
open ObjectLocale
open Objects (ObjectId Object Key)
open GeneratorMeta (V key str flag)
open Flow.Linear (Code machine effect sequence require require_eq fetch lookup_eq continue_eq
  store store_trace store_iff)
open Flow.Effect (Implements)
variable {h t u : World} {v : V} {id : ObjectId} {args : List V}
  {strict helper locale : Bool} {source : Receiver} {p : ObjectLocale.Program}
open Flow.Linear (store_on store_after store_bind store_read store_require)
open Values (Text)
variable {c : Command}

def silent : Nat → Option Nat → Code World Bool
  | _,none => .done true
  | 0,some _ => .done false
  | n+1,some i => .read fun h =>
    match h.node i with
    | none => .done false
    | some o =>
      if o.ownKeys.all (hidden o) then silent n o.prototype else .done false

theorem silent_eq (h : World) (n : Nat) (i : Option Nat) :
    effect (silent n i) h = some (quiet h n i,h) := by
  induction n generalizing i with
  | zero => cases i <;> rfl
  | succ n ih =>
    cases i with
    | none => rfl
    | some j =>
      rw [silent,effect,quiet]
      cases h.node j with
      | none => rfl
      | some o =>
        dsimp only
        cases o.ownKeys.all (hidden o) with
        | true => exact ih _
        | false => rfl

def note (e : Event) : Code World Unit := .read fun h => .write (record h e) (.done ())

def verifyLength (s : Text) : Code World Unit := .read fun h =>
  require (ready h) <| (allocate (.trial s)).bind fun i =>
    .read fun u => require (frozen u (.object i)) (note (.checkedWritable i))

theorem verify_eq (s h) : store (verifyLength s) h = verify h s := by
  rw [verifyLength,store_read,store_require,verify]
  apply continue_eq
  intro _
  rw [store_bind,allocate_eq]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [store_read,store_require]
  rfl

def action : Command → Code World Unit
  | .update edit => update edit
  | .same x y =>
    (expr x).bind fun v => (expr y).bind fun w =>
      require (Properties.same v w) (note (.same v w))
  | .throws r =>
    (method true r).bind fun
    | .typeError => note .rejected
    | _ => .blocked "expected TypeError"
  | .check b q =>
    (probe q).bind fun found => require (decide (found = b)) (note (.test b))
  | .save name => (readKey lengthKey).bind (save name)
  | .loop _ => .read fun h => (silent h.nodes.length (some localeId)).bind fun ok =>
    require (ready h && ok) (.done ())
  | .verify s => verifyLength s

theorem action_eq (c h) : store (action c) h = phase h c := by
  cases c with
  | update => exact update_eq _ _
  | same x y =>
    rw [action,phase]
    apply store_on (expr_eq x h)
    intro v t
    apply store_on (expr_eq y t)
    intro w u
    rw [store_require]
    rfl
  | throws r =>
    rw [action,phase]
    apply store_on (method_eq true r h)
    intro out t
    cases out <;> rfl
  | check b q =>
    rw [action,phase]
    apply store_on (probe_eq q h)
    intro found t
    rw [store_require]
    rfl
  | save name =>
    rw [action,phase]
    exact store_on (read_eq lengthKey h) (fun v t => save_eq name v t)
  | loop x =>
    rw [action,phase,store_read,store_bind,silent_eq]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [store_require]
    rfl
  | verify s => exact verify_eq _ _

def command (c : Command) : Code World Unit :=
  (action c).bind fun _ => .read fun t =>
    require (decide (t.extra.invalid = false)) (.done ())

theorem command_eq (c h) : store (command c) h = step h c := by
  rw [command,step]
  apply store_after (action_eq c h)
  intro t
  rw [store_read,store_require]
  rfl

theorem command_iff : Exec (command c) h () t ↔ Step h c t := by
  rw [Exec,store_trace,command_eq,step_iff]

end JsProof.Test262.ObjectLocaleComposition
