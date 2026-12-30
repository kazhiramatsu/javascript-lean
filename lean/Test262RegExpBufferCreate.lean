import ObjectRegExpBufferCompile
import Test262RegExpUnitNext
import Test262RegExpBufferFormsModel

/-! An initialized, extensible object with one writable own data
property. Its internal matcher is the rule decoded from the source
and flags. No other RegExp state is assumed on a fresh object. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.RegExpBufferCall
open Objects RegExpBuffer
open Values (Text Number)
open RegExpExec (lastKey)
open StringScripts (World getter)
open RegExpSteps (ops)
open RegExpTemplate (path text)
open RegExpMatch (Resolved)
open RegExpCore (AnswerId Materialized Hit Result last)
open StringFlags (prototype)
open RegExpConstructor (Initialized raw ready)

def index (n : Nat) : Objects.Value := .primitive (.number (.ofNat n))
def holder (n : Nat) : Object :=
  {prototype := some prototype,properties := [(lastKey,.data (index n) true false false)]}

theorem initial : holder 0 = RegExpConstructor.complete prototype := rfl

def accepts (s f : Text) :=
  (decode s f).isSome && Strings.allowed s && Strings.allowed f

def factory := {RegExpTemplate.factory with accepts := accepts}

def recognize (s f : Text) :=
  if Strings.allowed s && Strings.allowed f then decode s f else none

structure Built (s f : Text) (p : Rule) : Prop where
  pattern : Decoded s f p
  admit : factory.accepts s f = true
  patternValue : Strings.allowed s = true
  flagValue : Strings.allowed f = true

theorem recognized {s f p} (ok : recognize s f = some p) : Built s f p := by
  unfold recognize at ok
  split at ok
  next good =>
    obtain ⟨pattern,flags⟩ := Bool.and_eq_true_iff.mp good
    refine ⟨decoded ok,?_,pattern,flags⟩
    change accepts s f = true
    rw [accepts,ok,pattern,flags];rfl
  next => cases ok

structure Created (h : World) (s f : Text) (p : Rule) (id : ObjectId) (t : World) : Prop where
  code : Decoded s f p
  primitive : factory.strings.isRegExp h (text s) = some (.normal false,h)
  fresh : h.node id = none
  object : t.node id = some (holder 0)
  allocation : h.allocate (holder 0) = (id,t)
  complete : Initialized factory (h.allocate (raw prototype)).2 id (text s) f
    (.normal (ready id s f),t)

theorem Built.create {s f p} (ok : Built s f p) (h : World) :
    Created h s f p h.nodes.length (h.allocate (holder 0)).2 := by
  refine ⟨ok.pattern,rfl,h.allocate_fresh (holder 0),h.node_allocate (holder 0),rfl,?_⟩
  have first := Strings.coerce_iff.mp
    (Strings.MatchCreation.primitive ok.patternValue factory.strings (h.allocate (raw prototype)).2)
  have second := Strings.coerce_iff.mp
    (Strings.MatchCreation.primitive ok.flagValue factory.strings (h.allocate (raw prototype)).2)
  exact .normal (a := s) first (.normal second
    ⟨ok.admit,.normal (RegExpConstructor.set_zero h prototype getter 2) rfl⟩)

theorem primitive {s f p} (ok : Built s f p) (literal : Bool) :
    let h := RegExpTemplate.initial
    Resolved h (path literal) ∧ Created h s f p h.nodes.length (h.allocate (holder 0)).2 :=
  ⟨RegExpBufferForms.stable [] _,ok.create _⟩

variable {h : World} {i : ObjectId} {n : Nat}

theorem read (old : h.node i = some (holder n)) :
    Get ops.getter h i lastKey (.object i) ops.fuel (.normal (index n),h) := by
  apply get_iff.mpr
  change get _ _ _ _ _ (2+1) = _
  rw [Objects.get,Objects.search,old]
  rfl

theorem write (old : h.node i = some (holder n)) (m : Nat) :
    Set ops.setter h i lastKey (index m) (.object i) ops.fuel
      (.normal true,h.setNode i (holder m)) := by
  apply set_iff.mpr
  change set _ _ _ _ _ _ (2+1) = _
  rw [Objects.set,Objects.search,old]
  change writeData h lastKey (index m) (.object i) = _
  rw [writeData,old]
  rfl

end JsProof.Test262.RegExpBufferCall
