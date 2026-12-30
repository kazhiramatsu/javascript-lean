import Test262SmSuperAbsentLookup
import Test262SmSuperDeleteNamed

/-!
A detached method uses the ordinary strict or sloppy this binding. The local catch and harness catch consume a freshly allocated error using the actual class and method heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperAbsent
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open SmSuperSpread (cls)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)

open SmSuperAccess (constant)


open SmSuperDelete (Finds Finished receiver enter Seen stack)

open SmSuperAccess (hooks)
open AsyncActivation (bindThis)

open SmSuperDelete (project)

def proto := TargetSuper.proto (some 0) 9
def typeCtor := fn 1 "TypeError" 1 [link 8 false]
def start := stack SmSuperSpread.initial [proto,typeCtor,receiver 0]
def issue : Object := {prototype:=some 8}
def after (h : Store) := (h.allocate issue).2

-- A TypeError completion here comes from Invoke or GetV. Materialize
-- the object only at the handler, retaining every heap cell.
def signal : TryCatch.Action := fun h =>
  some (.thrown (.object h.nodes.length),(h.allocate issue).2)
def ignore : TryCatch.Handler := fun _ h => some (.returned .undef,h)

def catches (checked : Bool) (h : Store) := TryFlow.Execution .undef signal
  (some (if checked then SmCaught.catchError 9 else ignore)) none (project h)
  (.returned .undef,project (after h))

structure Caught (checked : Bool) (h : Store) : Prop where
  fresh : h.node h.nodes.length = none
  allocated : (after h).node h.nodes.length = some issue
  constructor : Get deny (after h) h.nodes.length (key "constructor") (.object h.nodes.length) 2
    (.normal (.object 9),after h)
  handled : catches checked h
  kept : ∀ i o, h.node i = some o → (after h).node i = some o

theorem caught (checked : Bool) {h : Store} (registered : h.node 8 = some proto) :
    Caught checked h := by
  have found : Get TryCatch.calls (project (after h)) h.nodes.length (key "constructor")
      (.object h.nodes.length) 2 (.normal (.object 9),project (after h)) :=
    ⟨_,.parent (h.node_allocate issue) rfl rfl (.own (Heap.allocate_preserves registered issue) rfl),.data⟩
  refine ⟨h.allocate_fresh issue,h.node_allocate _,
    ⟨_,.parent (h.node_allocate issue) rfl rfl (.own (Heap.allocate_preserves registered issue) rfl),.data⟩,
    ?_,
    fun _ _ old => Heap.allocate_preserves old _⟩
  unfold catches
  refine TryFlow.caught (x:=Objects.Value.object h.nodes.length) (t:=project (after h)) (e:=.returned .undef) rfl ?_
  cases checked with
  | false => rfl
  | true =>
    change SmCaught.catchError 9 (.object h.nodes.length) (project (after h)) = _
    unfold SmCaught.catchError
    rw [get_iff.mp found]
    rfl

def methodObject (name : String) (f : Nat) := SmSuperDelete.Named.literal name f

def chainHeap := stack start [methodObject "access" 12,fn 1 "access" 0]

structure Chain (strict : Bool) (k : Missing) (last : String) : Prop where
  allocation : SmSuperDelete.Named.Literal start chainHeap 11 "access" 0
  lookup : Finds chainHeap 11 "access" 12 1
  detached : Lookup chainHeap 11 (bindThis 10 strict .absent) k.name
  error : follow 11 (bindThis 10 strict .absent) k last chainHeap = some (.typeError,chainHeap)
  handler : Caught true chainHeap

theorem chain_ok (strict : Bool) (k : Missing) (last : String) : Chain strict k last := by
  have read : Lookup chainHeap 11 (bindThis 10 strict .absent) k.name :=
    missing (o:=methodObject "access" 12) _ _ rfl rfl rfl
  exact ⟨SmSuperDelete.Named.creates _ _ _,get_iff.mpr rfl,read,read.chain last,caught _ rfl⟩

end JsProof.Test262.SmSuperAbsent
