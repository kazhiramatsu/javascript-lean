import JModelModuleGoalRead
import FlowLinear
import Test262DynamicEval

/-!
The outer Script supplies a string value. Before parsing that value,
require an exact round trip through the supported ASCII projection.
The inner Script consists of one literal import followed by a
semicolon. Any leftover token blocks the parse.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.EvalText
open Test262 Test262.DynamicEval
open Values (Text)
open Flow (Runs System)
open Flow.Linear (machine effect fetch insist)
open ModuleAsync.Read (take)
open DynamicReuse.Read (literal)
variable {W Q R : Type} {sys : System W Q R} {s t : W} {strict : Bool} {src : String}
  {p : DynamicEval.Program} {units path : Text}

theorem caller_iff :
    Runs sys (GoalRead.readAs (Runtime.tokenize strict) DynamicEval.parse src) s p s ↔
      Caller strict src p := by
  rw [GoalRead.read_iff,and_iff_left rfl]
  constructor
  · intro h
    apply both _ strict
    cases strict with
    | false => exact h
    | true => rw [Runtime.tokenize_strict] at h; exact h
  · exact fun h => h.read

def unpack (units : Text) : Flow.Linear.Code W String :=
  fetch (Modules.Parse.ascii units) fun raw =>
    insist (decide ((bytes raw).map Char.toNat = units)) (.done raw)

theorem unpack_eq (w : W) :
    effect (unpack units) w = (DynamicEval.decode units).map (fun raw => (raw,w)) := by
  rw [unpack,DynamicEval.decode]
  cases Modules.Parse.ascii units with
  | none => rfl
  | some raw =>
    dsimp only [fetch,insist,Option.bind_eq_bind,Option.bind_some,guard]
    cases decide ((bytes raw).map Char.toNat = units) <;> rfl

def expression (units : Text) : Flow.Linear.Code W Text :=
  (unpack units).bind fun raw =>
    fetch (scan raw) fun ts =>
      fetch (literal ts) fun (path,rest) =>
        fetch (take [.semi] rest) fun
        | [] => .done path
        | _ => .blocked "trailing eval tokens"

theorem expression_eq (w : W) :
    effect (expression units) w = (body units).map (fun path => (path,w)) := by
  rw [expression,Flow.Linear.sequence,unpack_eq,body]
  cases DynamicEval.decode units with
  | none => rfl
  | some raw =>
    dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
    cases scan raw with
    | none => rfl
    | some ts =>
      dsimp only [fetch,Option.bind_some]
      cases literal ts with
      | none => rfl
      | some pair =>
        cases pair with
        | mk name rest =>
          dsimp only [fetch,Option.bind_some]
          cases take [.semi] rest with
          | none => rfl
          | some tail => cases tail <;> rfl

theorem expression_iff :
    Runs machine (expression units) s path t ↔ DynamicEval.Code units path ∧ s = t := by
  rw [Flow.Linear.runs_iff,expression_eq]
  constructor
  · cases e : body units with
    | none => intro h; cases h
    | some value => intro h; cases h; exact ⟨DynamicEval.read e,rfl⟩
  · rintro ⟨h,rfl⟩
    rw [h.parsed]; rfl

end JsProof.JSCert.Registered.EvalText
