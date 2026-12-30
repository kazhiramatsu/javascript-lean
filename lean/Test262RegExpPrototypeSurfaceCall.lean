import Test262RegExpPrototypeSurfaceKeys
import ObjectRegExpRecompileOrder
import ObjectRegExpUnitDispatch

/-! The intrinsic test method first coerces its subject, then reads
the exec property and calls the retrieved function. The intrinsic exec
and compile methods reject this receiver before any coercion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpPrototypeSurface
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open PrimitiveHome (key)
open RegExpFlags (Flag)
open RegExpDisplay (Render)
open IntrinsicOwn (Reads)
open RegExpPrototypeForeign

inductive Input where
  | flags
  | field (f : Field)
  deriving Repr, Lean.ToExpr, DecidableEq

def Input.key : Input → Key
  | .flags => Strings.Protocol.flags
  | .field f => f.key

def Input.expected : Input → Values.Datum
  | .flags => .text []
  | .field .source => .text RegExpDisplay.empty
  | .field (.flag _) => .undef

inductive Local (render : Render) (h : World) : Input → World → Prop where
  | individual (f : Field) :
      Borrowed h .home f.key (f.getter .home) t →
      direct render (f.getter .home) Side.home.rx [] t =
        (.normal (.primitive (Input.field f).expected),t) → Local render h (.field f) t
  | all :
      Borrowed h .home Strings.Protocol.flags (Side.home.atId 7) t →
      RegExpFlags.Executed (direct render) 1 t Side.home.rx
        (.normal (.primitive Input.flags.expected),t) → Local render h .flags t

theorem evaluated (root : Rooted h) (render : Render) (input : Input) :
    ∃ t, Local render h input t ∧ Rooted t := by
  cases input with
  | flags =>
    obtain ⟨t,read⟩ := takeFlags root .home
    exact ⟨t,.all read (aggregate read.keeps _ _),read.keeps⟩
  | field f =>
    obtain ⟨t,read⟩ := takeField root .home f
    refine ⟨t,.individual f read ?_,read.keeps⟩
    rw [invocation,own]
    cases f <;> rfl

def noneHere : RegExpUnit.Slots := fun _ => none
def dispatch (render : Render) := RegExpUnit.dispatch (unitOps render) noneHere (Side.home.atId 23)
def slots (h : World) : RegExpRecompile.Memory Unit State := ⟨h,fun _ => none⟩

structure Rejections (render : Render) (h : World) (pattern flags arg subject : Text) : Prop where
  readCompile : Reads h Side.home.proto (key "compile") (.object (Side.home.atId 22))
  compile : ∀ r, RegExpRecompile.Compiled r (slots h) Side.home.rx
    (text pattern) (text flags) (.typeError,slots h)
  readTest : Reads h Side.home.proto (key "test") (.object (Side.home.atId 24))
  coerced : Strings.toText (dispatch render).strings h (text arg) = some (.normal arg,h)
  invoked : RegExpExec.Executes (dispatch render) h Side.home.proto arg (.typeError,h)
  test : RegExpUnit.test (dispatch render) h Side.home.rx (text arg) = some (.typeError,h)
  readExec : Reads h Side.home.proto RegExpExec.execKey (.object (Side.home.atId 23))
  exec : RegExpUnit.exec (unitOps render) noneHere h Side.home.rx (text subject) = some (.typeError,h)

theorem rejections (root : Rooted h) (render : Render) (ok : Strings.allowed arg = true) :
    Rejections render h pattern flags arg subject := by
  have node := root (prototype .home).1
  have hit : Reads h Side.home.proto RegExpExec.execKey (.object (Side.home.atId 23)) :=
    IntrinsicOwn.reads node (w := true) (e := false) (c := true) rfl
  have read : RegExpExec.Read (dispatch render) h Side.home.proto RegExpExec.execKey
      (.normal (.object (Side.home.atId 23)),h) := hit _
  have err : RegExpExec.run (dispatch render) h Side.home.proto arg = some (.typeError,h) := by
    rw [RegExpExec.run,RegExpExec.read_iff.mpr read]
    change RegExpExec.dispatch (dispatch render) Side.home.proto arg (.object (Side.home.atId 23)) h = _
    unfold dispatch
    rw [RegExpUnit.direct]
    rfl
  have converted : Strings.toText (dispatch render).strings h (text arg) = some (.normal arg,h) :=
    Strings.Composition.as_text (Strings.allowed_iff.mp ok) _ _
  refine ⟨IntrinsicOwn.reads node (w := true) (e := false) (c := true) rfl,
    fun _ => .missing rfl,IntrinsicOwn.reads node (w := true) (e := false) (c := true) rfl,
    converted,RegExpExec.run_iff.mp err,?_,hit,?_⟩
  · rw [Side.rx,RegExpUnit.test,converted]
    change Outcome.after (RegExpExec.run (dispatch render) h Side.home.proto arg) _ = _
    rw [err];rfl
  · exact RegExpUnit.unbranded (slots := noneHere) (i := Side.home.proto) rfl _ _ _

end JsProof.Test262.RegExpPrototypeSurface
