import Test262StringPatternObjectInput

/-! A genuine RegExp receives the original receiver through a symbol
method. For an ordinary object, establish that the symbol is absent,
convert the receiver, allocate and initialize a RegExp from the
argument, then invoke the symbol method with the converted text. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.StringPatternObject
open Objects
open Values (Text)
open StringScripts (World State operations)
open StringPattern (Method)
open RegExpProtocol (Instance)
open StringPatternMethods (Methods)

def missing (m : Method) : RegExpMatch.Lookup :=
  ⟨StringPatternMethods.id,m.kind.key,.undef⟩

def argument := Objects.Value.object StringPatternMethods.id

def start (m : Method) (b : Methods) (s : Text) (h : World) :
    Option (Outcome State Objects.Value) := do
  let result ← StringPatternBuild.make (StringPatternMethods.ops b) h argument
  result.bind fun r t => StringPattern.invoke m r t (.primitive (.text s))

inductive Continue (m : Method) (s : Text) :
    Outcome State Instance → Outcome State Objects.Value → Prop where
  | thrown : Continue m s (.throwValue e,t) (.throwValue e,t)
  | failed : Continue m s (.typeError,t) (.typeError,t)
  | normal : StringPattern.Invoked m r t (.primitive (.text s)) out →
      Continue m s (.normal r,t) out

def Started (m : Method) (b : Methods) (s : Text) (h : World)
    (out : Outcome State Objects.Value) :=
  ∃ result, StringPatternBuild.Made (StringPatternMethods.ops b) h argument result ∧
    Continue m s result out

theorem started (ok : start m b s h = some out) : Started m b s h out := by
  obtain ⟨⟨c,t⟩,made,done⟩ := Assign.bind_some_iff.mp ok
  refine ⟨_,StringPatternBuild.made made,?_⟩
  cases c with
  | normal => exact .normal (StringPattern.invoked done)
  | typeError => cases done;exact .failed
  | throwValue => cases done;exact .thrown

def dispatch (m : Method) (h : World) (v : Objects.Value) :
    Stored → Option (Outcome State Objects.Value)
  | .constructed r => StringPattern.invoke m r h v
  | .ordinary b => do
    guard ((missing m).check h)
    let (.normal s,t) ← Strings.toText operations h v | none
    start m b s t

inductive Dispatched (m : Method) (h : World) (v : Objects.Value) :
    Stored → Outcome State Objects.Value → Prop where
  | constructed : StringPattern.Invoked m r h v out → Dispatched m h v (.constructed r) out
  | ordinary : (missing m).Read h → StringPattern.Converted h v s t →
      Started m b s t out → Dispatched m h v (.ordinary b) out

theorem dispatched (ok : dispatch m h v x = some out) : Dispatched m h v x out := by
  cases x with
  | constructed => exact .constructed (StringPattern.invoked ok)
  | ordinary =>
    rw [dispatch] at ok
    obtain ⟨_,absent,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨c,t⟩,converted,done⟩ := Assign.bind_some_iff.mp rest
    cases c with
    | normal =>
      exact .ordinary (RegExpMatch.Lookup.read (GeneratorMeta.guarded absent))
        (Strings.coerce_iff.mp converted) (started done)
    | _ => cases done

def call (m : Method) (x : Stored) (h : World) (v : Objects.Value) :
    Option (Outcome State Objects.Value) := do
  let (.normal (.object i),t) ← m.lookup h v | none
  guard (decide (i = m.owner))
  dispatch m t v x

def Called (m : Method) (x : Stored) (h : World) (v : Objects.Value)
    (out : Outcome State Objects.Value) :=
  ∃ t, StringPattern.Selected m h v t ∧ Strings.nullish v = false ∧ Dispatched m t v x out

theorem called (ok : call m x h v = some out) : Called m x h v out := by
  obtain ⟨⟨c,t⟩,look,rest⟩ := Assign.bind_some_iff.mp ok
  cases c with
  | normal val =>
    cases val with
    | object i =>
      obtain ⟨_,found,done⟩ := Assign.bind_some_iff.mp rest
      have eq : i = m.owner := of_decide_eq_true (GeneratorMeta.guarded found)
      subst i
      have sel := StringPattern.selected look
      exact ⟨t,sel,sel.coercible,dispatched done⟩
    | _ => cases rest
  | _ => cases rest

end JsProof.Test262.StringPatternObject
