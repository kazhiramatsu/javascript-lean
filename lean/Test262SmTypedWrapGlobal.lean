import Test262SmTypedWrapDescriptor
import Test262SmTypedWrapDynamic
import Test262EvalResultTransfer

/-!
Indirect eval keeps its var bindings on the foreign global for both outer Script modes. The caller's exported constructor cannot change the foreign ArrayBuffer binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedWrap
open Objects
open Values (Text Number Datum)
open GeneratorMeta (V key str flag num unpack repack guarded ascii)
open TypedArrays (Witness Element)
open TypedArrays.Species (big)
open TypedArrays.Construction (Initialized)
open TypedArrays.Copy (Path geometry target)
open TypedArrays.Transfer (Copied lane)
open TypedCtorCopy (destination readAt Converted)
open TypedArrayIndex (Filled region converted exactCell Snapshot)
open TypedArrayResize (format)
open ByteConversions (atIndex)
open DataViews (Bytes)
open SmTypedShell (Ctor roster Group)
open FunctionNew (Store deny)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open SmSuperSpread (number)


open GeneratorMeta (fn)
open Objects.Properties (Applies Fields applyOne_iff)
open EvalResult (Engine Performs perform_iff)

namespace Globals
-- The foreign global projection shares descriptor object identities 5
-- and 7 with the control projection. Cell 9 stands for the caller's
-- ArrayBuffer, which the Script exports but never consults.
def other := key "otherArrayBuffer"
def saved := key "origSpecies"
def temp := key "modSpecies"
def obj : Objects.Object := {prototype:=some 0}
def key0 := obj.put other (.fresh (.object 9))
def key1 := key0.put saved (.fresh .undef)
def key2 := key1.put temp (.fresh .undef)
def key3 := key2.put saved (.fresh (.object 5))
def key4 := key3.put temp (.fresh (.object 7))
def initial := ((Attributes.stable.allocate obj).2.allocate (fn 1 "ArrayBuffer" 1)).2
def state (o : Objects.Object) := initial.setNode 8 o
def varFields := Fields.full (Descriptor.fresh .undef)

def Written (h : Store) (k : Key) (i : Nat) (t : Store) :=
  ∀ call : Calls Unit, set call h 8 k (.object i) (.object 8) 2 = some (.normal true,t)

def Reads (k : Key) (i : Nat) :=
  ∀ call : Calls Unit, Get call (state key4) 8 k (.object 8) 1 (.normal (.object i),state key4)

structure Bound : Prop where
  foreign : BufferMeta.ctor ≠ 9
  assign : Written initial other 9 (state key0)
  first : Applies .object (state key0) 8 saved varFields (.normal (.object 8),state key1)
  second : Applies .object (state key1) 8 temp varFields (.normal (.object 8),state key2)
  orig : Written (state key2) saved 5 (state key3)
  mod : Written (state key3) temp 7 (state key4)
  visible : Reads saved 5 ∧ Reads temp 7 ∧ Reads other 9

theorem bindings : Bound :=
  ⟨by decide,fun _ => rfl,applyOne_iff.mp rfl,applyOne_iff.mp rfl,
    fun _ => rfl,fun _ => rfl,fun _ => get_iff.mpr rfl,fun _ => get_iff.mpr rfl,
    fun _ => get_iff.mpr rfl⟩

end Globals

-- The grammar and effect of each of the four admitted eval fragments
-- are supplied separately. None may inherit strictness from its caller.
def scriptEngine {S} (test : Tokens → Bool)
    (effect : S → Option (EvalResult.Completion × S)) : Engine Unit S :=
  ⟨fun s => if reads s test then some (.body false ()) else none,
    fun direct strict _ h => if direct || strict then none else effect h⟩

theorem executes {S} {s test} {effect : S → Option (EvalResult.Completion × S)}
    {h t : S} {v} (caller : Bool) (parsed : Read s test) (step : effect h = some (v,t)) :
    Performs (scriptEngine test effect) true ⟨caller,false⟩ (.primitive (.text s)) h
      (EvalResult.transfer v) t := by
  refine .complete (body:=()) (directive:=false) rfl rfl ?_ step
  change (if reads s test then some _ else none) = _
  rw [reads_iff.mpr parsed]
  rfl

theorem disabled {S} (s : Text) (caller) (test : Tokens → Bool)
    (effect : S → Option (EvalResult.Completion × S)) (h : S) :
    EvalResult.perform (scriptEngine test effect) false ⟨caller,false⟩
      (.primitive (.text s)) h = none :=
  EvalResult.disabled _ _ _ rfl

def setupEffect (h : Store) : Option (EvalResult.Completion × Store) := do
  let (.normal _,a) ← Objects.Properties.applyOne .object h 8 Globals.saved Globals.varFields | none
  let (.normal _,b) ← Objects.Properties.applyOne .object a 8 Globals.temp Globals.varFields | none
  let (.normal true,c) ← set deny b 8 Globals.saved (.object 5) (.object 8) 2 | none
  let (.normal true,d) ← set deny c 8 Globals.temp (.object 7) (.object 8) 2 | none
  pure (.empty,d)

def modifyEffect (restore : Bool) (h : Store) : Option (EvalResult.Completion × Store) := do
  let k := if restore then Globals.saved else Globals.temp
  let (.normal (.object i),_) ← get deny (Globals.state Globals.key4) 8 k (.object 8) 1 | none
  let (.normal v,t) ← Attributes.replace h i | none
  pure (.normal v,t)

def Executed (s : Text) (test : Tokens → Bool)
    (effect : Store → Option (EvalResult.Completion × Store)) (h : Store) (v : V) (t : Store) :=
  ∀ caller, Performs (scriptEngine test effect) true ⟨caller,false⟩ (.primitive (.text s))
    h (.normal v) t

def Evaluated (p : Program) :=
  Executed p.vars (fun t => decide (setup "var" t = some (p.message,[])))
    setupEffect (Globals.state Globals.key0) .undef (Globals.state Globals.key4) ∧
  Executed p.replace (fun t => decide (define false t = some []))
    (modifyEffect false) Attributes.stable (.object BufferMeta.ctor) Attributes.poisoned ∧
  Executed p.restore (fun t => decide (define true t = some []))
    (modifyEffect true) Attributes.poisoned (.object BufferMeta.ctor) Attributes.stable

theorem evaluated {p} (ok : Checked p) : Evaluated p :=
  ⟨fun caller => executes (v:=.empty) caller ok.vars rfl,
    fun caller => executes (v:=.normal (.object BufferMeta.ctor)) caller ok.replace rfl,
    fun caller => executes (v:=.normal (.object BufferMeta.ctor)) caller ok.restore rfl⟩

end JsProof.Test262.SmTypedWrap
