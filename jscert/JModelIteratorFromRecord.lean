import JModelIteratorFromOpen

/-!
Capture next exactly once after successful receiver resolution. Errors retain the state from the getter or call, and all non-string primitives fail before any hooks are reached.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorConversion
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open Iteration.From (Config Handle)
variable {S : Type}

def capture (ops : Hooks S) : Objects.Completion ObjectId → Code (Heap S) (Objects.Completion Record)
  | .normal i => Flow.TypedSequence.capture ops i
  | .typeError => .done .typeError
  | .throwValue e => .done (.throwValue e)

theorem capture_eq (ops : Hooks S) (out : Outcome S ObjectId) :
    effect (capture ops out.1) out.2 = out.bind (fun i t => Iteration.direct ops t i) := by
  obtain ⟨exit,u⟩ := out
  cases exit with
  | normal i => exact Flow.TypedSequence.capture_effect ops i u
  | _ => rfl

def obtainRecord (ops : Hooks S) (cfg : Config) : V → Code (Heap S) (Objects.Completion Record)
  | .primitive (.text s) =>
    let self : V := .primitive (.text s)
    (get ops cfg.stringProto (.symbol cfg.symbol) self).bind fun exit =>
      (resolve ops self none exit).bind (capture ops)
  | .object i =>
    (get ops i (.symbol cfg.symbol) (.object i)).bind fun exit =>
      (resolve ops (.object i) (some i) exit).bind (capture ops)
  | _ => .done .typeError

theorem obtain_eq (ops : Hooks S) (cfg : Config) (v : V) (h : Heap S) :
    effect (obtainRecord ops cfg v) h = Iteration.From.obtainRecord ops cfg h v := by
  cases v with
  | primitive d =>
    cases d with
    | text s =>
      rw [obtainRecord,Iteration.From.obtainRecord]
      dsimp only
      rw [sequence,get_eq]
      apply continue_eq
      rintro ⟨r,t⟩
      rw [sequence,string_eq]
      exact capture_eq ops _
    | _ => rfl
  | object i =>
    change effect (obtainRecord ops cfg (.object i)) h = Iteration.flattenable ops h cfg.symbol (.object i)
    rw [obtainRecord,sequence,get_eq,Iteration.flattenable]
    apply continue_eq
    rintro ⟨r,t⟩
    rw [sequence,object_eq]
    exact capture_eq ops _
  | symbol => rfl

theorem obtain_iff {ops : Hooks S} {cfg : Config} {v : V} {h t : Heap S}
    {r : Objects.Completion Record} :
    Ends (obtainRecord ops cfg v) h r t ↔ Iteration.From.Obtained ops cfg h v (r,t) := by
  rw [relation,Flow.Linear.runs_iff,obtain_eq,Iteration.From.obtained_iff]

theorem string_receiver {ops : Hooks S} {cfg : Config} {s : Values.Text} {h t u : Heap S}
    {fn i : ObjectId}
    (hit : Get ops.call h cfg.stringProto (.symbol cfg.symbol)
      (.primitive (.text s)) h.nodes.length (.normal (.object fn),t))
    (callable : ops.callable t fn = true)
    (called : ops.call fn (.primitive (.text s)) [] t = (.normal (.object i),u)) :
    effect (obtainRecord ops cfg (.primitive (.text s))) h =
      effect (Flow.TypedSequence.capture ops i) u := by
  rw [obtain_eq,Flow.TypedSequence.capture_effect]
  exact Iteration.From.get_string hit callable called

end JsProof.JSCert.Registered.IteratorConversion
