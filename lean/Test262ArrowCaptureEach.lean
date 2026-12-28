import Test262ArrowCaptureTarget
import ObjectArrayCallback

/-!
A one-element array literal is distinct from a one-argument Array constructor.
The existing ArrayCallback model performs the length read, HasProperty,
Get and Call with the supplied thisArg and the three callback arguments.
The callback itself checks the distinct lexical Script receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArrowCapture
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open FunctionReturn (Env fetch initializeNames)
open GeneratorMeta (fn flag hidden)
open Objects.ArrayCallback (bindThis)

namespace Each
open Objects.ArrayCallback (Request Invocation Ops Trail Executes)

def other : ObjectId := 6
def method : ObjectId := 7
def arrayProto : ObjectId := 8
def source : ObjectId := 9
def callback : ObjectId := 10

def base : Store :=
  let t := (initial.allocate literal).2
  let u := (t.allocate (fn 1 "forEach" 1)).2
  let p := (Objects.Arrays.build (some 0) 0 []).put (key "forEach") (.data (.object method) true false true)
  (u.allocate p).2

def seed (n : Nat) : Option Store := do
  let a ← Objects.Arrays.literal (some arrayProto) [some (num n)]
  let (i,h) := base.allocate a
  guard ((← link h i "forEach") = method)
  pure (h.allocate arrow).2

def input (n : Nat) : Store :=
  let a := Objects.Arrays.build (some arrayProto) 1 [some (num n)]
  ((base.allocate a).2.allocate arrow).2

theorem prepared (n : Nat) :
    seed n = some (input n) ∧
    (input n).node other = some literal ∧
    (input n).node callback = some arrow ∧
    Objects.Get deny (input n) source (key "forEach") (.object source) 3
      (.normal (.object method),input n) ∧
    Objects.Get deny (input n) source (Objects.Assign.indexKey 0) (.object source) 3
      (.normal (num n),input n) :=
  ⟨rfl,rfl,rfl,Objects.get_iff.mpr rfl,Objects.get_iff.mpr rfl⟩

/-- Script-level this is the global this value even in strict code. -/
def lexicalThis : Closure := ⟨.function ⟨.object globalId,none⟩ [],"value",.receiver⟩

def call (h : Store) (q : Invocation) : Option (Outcome Memory V) := do
  guard (q.callback = .object callback ∧ h.extra.calls = 0)
  let u := Target.bump h false
  let x ← lexicalThis.invoke q.thisArg q.args
  guard (x ≠ .object other)
  pure (.normal .undef,u)

theorem callback_effect (h : Store) (zero : h.extra.calls = 0) (that : V) (args : List V) :
    lexicalThis.invoke that args = some (.object globalId) ∧
    call h ⟨.object callback,that,args⟩ = some (.normal .undef,Target.bump h false) :=
  ⟨rfl,repack (permit ⟨rfl,zero⟩) (repack (receiver _ _ _ _)
    (repack (permit (show Objects.Value.object globalId ≠ .object other by decide)) rfl))⟩

def ops : Ops Memory where
  base := Objects.ArraySearch.ordinary deny (fun _ _ => none) fun h v => do
    let .primitive (.number n) := v | none
    pure (.normal (Objects.ArraySearch.truncate n),h)
  callable _ f := decide (f = .object callback)
  invoke := call
  allocate _ _ _ := none
  create _ _ _ _ := none

def request : Request := ⟨.forEach,.object source,.object callback,some (.object other)⟩

def invocation (n : Nat) : Invocation :=
  ⟨.object callback,.object other,[num n,num 0,.object source]⟩

def trail (n : Nat) : Trail Memory :=
  ⟨.normal .undef,Target.bump (input n) false,[⟨0,.normal (some (num n)),some (invocation n)⟩]⟩

theorem traced (n : Nat) : Objects.ArrayCallback.run ops (input n) request 1 = some (trail n) := rfl

theorem visits_once (n : Nat) :
    Executes ops (input n) request (trail n) ∧ (trail n).heap.extra.calls = 1 ∧
    (trail n).events.map (·.call) = [some (invocation n)] ∧
    (invocation n).thisArg = .object other ∧
    lexicalThis.invoke (invocation n).thisArg (invocation n).args = some (.object globalId) ∧
    globalId ≠ other :=
  ⟨(Objects.ArrayCallback.run_iff.mp (traced n)).1,rfl,rfl,rfl,rfl,by decide⟩

def run (n : Nat) : Option Nat := do
  let h ← seed n
  let t ← Objects.ArrayCallback.run ops h request 1
  let .normal .undef := t.result | none
  pure t.heap.extra.calls

theorem counted (n : Nat) : run n = some 1 :=
  repack (prepared n).1 (repack (traced n) rfl)
end Each

end JsProof.Test262.ArrowCapture
