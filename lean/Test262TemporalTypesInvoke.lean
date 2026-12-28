import Test262TemporalTypesPrepare

/-!
Only a successfully converted leading argument can enter the options
gate. A prior range failure carries its own trace and cannot invoke
the gate. The expected constructor is read from the fresh exception.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalTypes
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live)
open GeneratorMeta (V key ascii)
open Values (Text Datum)

variable {S : Type} {w t : World S} {r : Realm} {s : Site} {e : TypeErrorInfo} {i : ObjectId} {a : Attempt} {x : V} {strict : Bool}

structure Context (r : Realm) (e : TypeErrorInfo) (s : Site) (w : World S) (i : ObjectId) : Prop where
  global : Global r e s w
  clean : Clean r w
  receiver : s.op.proto = true → Ready r w s.family i

theorem Context.preserved (h : Context r e s w i) (later : w.extendsHeap t) :
    Context r e s t i :=
  ⟨h.global.preserved later,h.clean.preserved later,fun inst => (h.receiver inst).preserved later⟩

inductive AfterOperand (S A : Type) where
  | rangeError (heap : Heap S)
  | options (outcome : Option (Outcome S A))

def finish (s : Site) (v : V) (w : World S) {A : Type} (step : Stage)
    (next : Options.Argument → Heap S → Option (Outcome S A)) : AfterOperand S A :=
  match step with
  | .proceed => .options (Options.resolve (parameter s) v w.heap next)
  | .range => .rangeError w.heap

inductive Terminated (s : Site) (v : V) (w : World S) : Stage → Fault → Prop where
  | first : (∀ (A : Type) (next : Options.Argument → Heap S → Option (Outcome S A)),
      finish s v w .range next = .rangeError w.heap) → Terminated s v w .range .range
  | option : (∀ (A : Type) (next : Options.Argument → Heap S → Option (Outcome S A)),
      finish s v w .proceed next = .options (some (.typeError,w.heap))) →
      Terminated s v w .proceed .type

theorem terminates (w : World S) (bad : wrong (parameter s) x = true) (out : Stage) :
    Terminated s x w out (stageError out) := by
  cases out with
  | range => exact .first (fun _ _ => rfl)
  | proceed => exact .option (fun A next => congrArg AfterOperand.options (fails bad w A next))

def supplied (present : Bool) (x : V) := if present then [x] else []

structure Call (strict present : Bool) (r : Realm) (e : TypeErrorInfo) (s : Site)
    (i : ObjectId) (a : Attempt) (x : V) (w u v t : World S)
    (args : List V) (out : Stage) : Prop where
  resolves : TemporalBuiltin.Resolved strict w.heap r.root r.fn s.target
  callable : r.calls r.fn = true
  member : s.op.proto = true → TemporalInvalid.MemberLookup r s w i
  evaluated : Operands r s w a.input args u out v
  entered : s.op.proto = true → TemporalInvalid.Enters s u i (args ++ supplied present x)
  argument : present = false → x = .undef
  stop : Terminated s x v out a.fault
  caught : Caught r e v t a.fault

def Invoke (strict present : Bool) (r : Realm) (e : TypeErrorInfo) (s : Site) (i : ObjectId)
    (a : Attempt) (x : V) (w t : World S) :=
  ∃ u v args out, Call strict present r e s i a x w u v t args out

theorem invoke (strict present : Bool) (h : Context r e s w i)
    (ok : Attempt.ok s a = true) (bad : wrong (parameter s) x = true)
    (missing : present = false → x = .undef) :
    ∃ t, Invoke strict present r e s i a x w t ∧ w.extendsHeap t := by
  obtain ⟨out,prepare,expect⟩ := stage ok
  obtain ⟨args,u,v,recipe,wu,uv⟩ := prepared h.clean prepare
  have wv := World.append wu uv
  obtain ⟨t,raised,vt⟩ := caught (h.global.preserved wv) a.fault
  have stop := terminates v bad out
  rw [expect] at stop
  exact ⟨_,⟨u,v,args,out,h.global.site.resolved strict,h.global.site.callable,
    fun member => (h.receiver member).method h.global.site member,recipe,
    fun member => TemporalInvalid.enters ((h.receiver member).preserved wu) _,
    missing,stop,raised⟩,World.append wv vt⟩

end JsProof.Test262.TemporalTypes
