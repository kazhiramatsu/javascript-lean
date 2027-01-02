import FlowAnnexConflictResolve
import FlowLinearGuard
import Test262WithEvalReference

/-!
Successful eval environment operations. The resolver checks each
record and retains the heap after each HasBinding test, including
unscopables calls. Read and write run on the selected record. Abrupt
resolution or property operations cannot supply a normal trace here.
The ES5 comparison is JsInterpreter.v's identifier_resolution. The
unscopables lookup uses the newer ordinary object rules.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalReference
open Objects Objects.Compound Flow.Linear
open GeneratorMeta (V)
open AnnexConflictComposition (resolve resolution resolve_iff)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {S A : Type} {c : Env.Context S} {chain : List Env.Record} {owner : Env.Record}
  {h t u : Heap S} {v : V}


def normalOnly (f : Flow.ObjectEffect.Operation S A) : Code (Heap S) A :=
  (Flow.ObjectEffect.lift f).bind fun
    | .normal x => .done x
    | _ => .blocked "abrupt environment operation"

theorem normal_iff {f : Flow.ObjectEffect.Operation S A} {x} :
    Trace (normalOnly f) h x t ↔ f h = some (.normal x,t) := by
  rw [Trace,trace_iff,normalOnly,sequence,implementation_eq (Flow.ObjectEffect.atomic _)]
  cases f h with
  | none => exact ⟨(fun bad => nomatch bad),fun bad => nomatch bad⟩
  | some pair =>
    obtain ⟨r,u⟩ := pair
    cases r with
    | normal v =>
      constructor <;> intro hit <;> cases hit <;> rfl
    | typeError | throwValue =>
      exact ⟨(fun bad => nomatch bad),fun bad => nomatch bad⟩

def locate (c : Env.Context S) (chain : List Env.Record) : Code (Heap S) Env.Record :=
  (resolve c chain).bind fun
    | .normal (some r) => .done r
    | _ => .blocked "name has no resolved binding"

theorem locate_iff :
    Trace (locate c chain) h owner t ↔ Env.Resolves c h chain (.normal (some owner),t) := by
  rw [locate,bind_iff]
  constructor
  · rintro ⟨out,u,ran,last⟩
    rw [Trace,trace_iff] at last
    cases out with
    | normal r =>
      cases r with
      | some r => cases last; exact resolve_iff.mp ran
      | none => cases last
    | _ => cases last
  · exact fun hit => ⟨_,_,resolve_iff.mpr hit,done_iff.mpr ⟨rfl,rfl⟩⟩

def read (c : Env.Context S) (chain : List Env.Record) : Code (Heap S) (Env.Record × V) :=
  (locate c chain).bind fun r => normalOnly fun h => Env.read c h (some r)

theorem read_iff :
    Trace (read c chain) h (owner,v) t ↔
      ∃ u, Env.Resolves c h chain (.normal (some owner),u) ∧
        Env.read c u (some owner) = some (.normal (owner,v),t) := by
  rw [read,bind_iff]
  constructor
  · rintro ⟨r,u,lookup,get⟩
    have hit := normal_iff.mp get
    cases Env.retained hit
    exact ⟨_,locate_iff.mp lookup,hit⟩
  · rintro ⟨_,found,get⟩
    exact ⟨_,_,locate_iff.mpr found,normal_iff.mpr get⟩

def write (c : Env.Context S) (owner : Env.Record) (v : V) : Code (Heap S) Unit :=
  normalOnly fun h => Env.write c h owner v

theorem write_iff : Trace (write c owner v) h () t ↔
    Env.write c h owner v = some (.normal (),t) := normal_iff

def assign (c : Env.Context S) (chain : List Env.Record) (owner : Env.Record)
    (rhs : Code (Heap S) V) : Code (Heap S) V :=
  (locate c chain).bind fun r => require (r = owner) <|
    rhs.bind fun v => (write c r v).bind fun _ => .done v

theorem assign_iff {rhs : Code (Heap S) V} :
    Trace (assign c chain owner rhs) h v t ↔
      ∃ first second, Trace (locate c chain) h owner first ∧
        Trace rhs first v second ∧ Trace (write c owner v) second () t := by
  rw [assign,bind_iff]
  constructor
  · rintro ⟨r,first,look,rest⟩
    obtain ⟨rfl,body⟩ := require_iff.mp (Flow.VM.execution_iff.mp rest)
    obtain ⟨w,second,ran,set⟩ := bind_iff.mp (Flow.VM.execution_iff.mpr body)
    obtain ⟨last,stored,fin⟩ := then_iff.mp set
    obtain ⟨rfl,rfl⟩ := done_iff.mp fin
    exact ⟨_,_,look,ran,stored⟩
  · rintro ⟨first,second,found,ran,set⟩
    refine ⟨_,_,found,Flow.VM.execution_iff.mpr (require_iff.mpr ⟨rfl,?_⟩)⟩
    exact Flow.VM.execution_iff.mp (bind_iff.mpr
      ⟨_,_,ran,then_iff.mpr ⟨_,set,done_iff.mpr ⟨rfl,rfl⟩⟩⟩)

theorem assigned {rhs : Code (Heap S) V} :
    Trace (assign c chain owner rhs) h v t ↔
      WithEval.Assigned c chain owner (effect rhs) h v t := by
  rw [assign_iff,WithEval.Assigned]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr locate_iff (and_congr trace_iff write_iff)

theorem assign_eq (c : Env.Context S) (chain : List Env.Record) (owner : Env.Record)
    (rhs : Code (Heap S) V) (h : Heap S) :
    effect (assign c chain owner rhs) h = WithEval.assign c chain owner (effect rhs) h :=
  implementation_eq (x := assign c chain owner rhs)
    (f := WithEval.assign c chain owner (effect rhs))
    (Flow.VM.execution_iff.symm.trans (assigned.trans WithEval.assign_iff.symm)) h

end JsProof.Test262.EvalReference
