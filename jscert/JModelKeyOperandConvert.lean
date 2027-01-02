import JModelKeyOperandAccess

/-!
Resolve each conversion method by ordinary Get with the key object
as receiver. On success, carry the new heap to the descriptor code.
A conversion exception bypasses all descriptor checks and writes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.KeyArgument
open Test262 Test262.KeyOperand
open Objects (ObjectId Heap Key)
open Flow.Linear (Code machine insist insisting fetch fetching)
open AsyncMachine (Ends)
variable {h t u : KeyOperand.World} {xs ys : List KeyOperand.Setup}
  {i j : ObjectId} {k : Key} {x : KeyOperand.V} {c : KeyOperand.Call}
  {req : KeyOperand.Request} {ans : KeyOperand.Answer}
  {p : KeyOperand.Program} {strict : Bool} {src : String}

def methods : Flow.Coercion.Methods KeyOperand.State Empty Empty where
  get i k := .read fun h =>
    Flow.OrdinaryAccess.get (ArrayLengthVM.fire noAccessors) i k (.object i) h.nodes.length
  callable := ops.callable
  call f self args := Flow.ObjectEffect.lift fun h => ops.call h f self args

theorem models : Flow.Coercion.Models machine methods ops := by
  refine ⟨?_,fun _ _ => rfl,fun _ _ _ => Flow.ObjectEffect.atomic _⟩
  intro i k h out t
  exact Flow.Runs.read_iff.trans
    (Flow.OrdinaryAccess.get_iff (ArrayLengthVM.dispatched noAccessors) i k (.object i)
      h.nodes.length)

def key (x : KeyOperand.V) : Expr Key :=
  Flow.Reflected.key methods 0 render x

theorem key_iff {out : Objects.Completion Key} :
    Flow.Runs machine (key x) h out t ↔
    Objects.Conversion.StringKey.Converts render ops 0 h x (out,t) :=
  (Flow.Reflected.key_iff models 0 render x).trans Objects.Conversion.StringKey.run_iff

def execute (c : KeyOperand.Call) : Expr KeyOperand.V :=
  Flow.ObjectEffect.next (key c.key) fun k => access c.target k c.desc

theorem executes : Ends (execute c) c.heap ans t ↔ Executes c (ans,t) := by
  rw [AsyncMachine.relation]
  exact Iff.trans (Flow.ObjectEffect.chain (Flow.Reflected.key_iff models 0 render c.key)
    (g := fun k h => KeyOperand.access c.target k h c.desc) (fun _ => implemented))
    KeyOperand.execute_iff

theorem conversion_error :
    Ends (execute c) c.heap .typeError t ↔ Ends (key c.key) c.heap .typeError t := by
  rw [executes,← KeyOperand.execute_iff,failed,AsyncMachine.relation,key_iff]
  rfl

theorem continues (got : Ends (key c.key) c.heap (.normal k) h) :
    Ends (execute c) c.heap ans t ↔ Ends (access c.target k c.desc) h ans t := by
  have ran := (Flow.Reflected.key_iff models 0 render c.key).mp (AsyncMachine.relation.mp got)
  rw [executes,← KeyOperand.execute_iff,KeyOperand.execute]
  dsimp only at ran
  rw [ran,AsyncMachine.relation,implemented]
  rfl

end JsProof.JSCert.Registered.KeyArgument
