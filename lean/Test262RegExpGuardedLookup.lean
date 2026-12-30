import Test262RegExpGuardedParser
import ObjectRegExpToString
import Test262RegExpRecompileDisplay
import ObjectRegExpContextEntry

/-! Connect the short-input lemma to RegExpBuiltinExec and dynamic
RegExpExec. The successful branch of the check performs descriptor
searches, never expanding a numeric quantifier. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpGuarded
open Objects
open Values (Text Datum Number)
open StringScripts (World State)
open Objects.RegExpContext (Rule Term)
open RegExpShortInput (unit leading Enough)
open RegExpTemplate (text)
open RegExpSteps (ops)
open RegExpExec (execKey lastKey)
open RegExpDisplay (Original Render)
open Objects.RegExpContext.Entry (dispatch)
open StringMatchIterator (builtinExec)
open RegExpRecompile (scope ports readsFlags)
open PrimitiveHome (key)

def field (h : World) (i : ObjectId) (k : Key) (v : Objects.Value) : Bool :=
  match search h i k 3 with
  | some (some ⟨_,.data actual ..⟩) => decide (actual = v)
  | _ => false

theorem data (call : Calls State) (ok : field h i k v = true) :
    Get call h i k (.object i) 3 (.normal v,h) := by
  unfold field at ok
  split at ok
  next owner actual w e c found =>
    have eq := of_decide_eq_true ok
    subst actual
    exact ⟨_,search_iff.mpr found,read_iff.mpr rfl⟩
  next => cases ok

def snapshot (h : World) : RegExpRecompile.Machine := ⟨h,fun _ => none⟩
def original (p : Probe) : Original := ⟨p.source,[]⟩

def matchedOriginal (p : Probe) : Original :=
  ⟨match p.mode with
    | .print _ => RegExpToString.combine p.source []
    | _ => p.source, []⟩

def native (i : ObjectId) (p : Probe) : RegExpUnit.Ops State :=
  {ops with getter := StringFlags.getter (scope i (matchedOriginal p))}

def slots (i : ObjectId) (p : Probe) : Objects.RegExpContext.Entry.Slots :=
  fun j => if j = i then some (code p) else none

def dynamic (i : ObjectId) (p : Probe) :=
  dispatch (native i p) (slots i p) builtinExec

def guardAt (h : World) (i : ObjectId) (p : Probe) :=
  (p.valid && RegExpCore.supported (code p).header p.subject) &&
    (field h i execKey (.object builtinExec) &&
      field h i lastKey (.primitive (.number .posZero)))

structure Local (h : World) (i : ObjectId) (p : Probe) : Prop where
  bound : Ready p
  ordinary : Objects.RegExpContext.Executed (native i p) (code p) h i p.subject (.normal none,h)
  dynamicCall : RegExpExec.Executes (dynamic i p) h i p.subject (.normal none,h)

theorem local_ok (ok : guardAt h i p = true) : Local h i p := by
  obtain ⟨rules,lookups⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨valid,supported⟩ := Bool.and_eq_true_iff.mp rules
  obtain ⟨exec,index⟩ := Bool.and_eq_true_iff.mp lookups
  have prep := ready valid
  have miss := RegExpShortInput.unchanged (ops := native i p) (p := code p) supported rfl
    (data _ index) (n := .posZero) rfl (prep.search .posZero)
  have stored : slots i p i = some (code p) := by rw [slots,ite_eq_left rfl]
  exact ⟨prep,miss,(Objects.RegExpContext.Entry.executes (ops := native i p)
    (fn := builtinExec) (data _ exec) stored).mpr miss⟩

end JsProof.Test262.RegExpGuarded
