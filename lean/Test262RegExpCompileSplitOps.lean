import ObjectRegExpMutableConstruct
import Test262RegExpCompileSplitHook

/-! The IsRegExp hook participates in species construction.
A conversion hook on the limit runs only after splitter and result
allocation. Splitter execution reads its own saved pattern. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCompileSplit
open Objects
open Values (Text)
open StringScripts (World State matchKey)
open RegExpConstructor (runOn BuiltOn runOn_iff ready)
open RegExpMatchAll (Matcher)

def Site.isRx (x : Site) (h : World) : Objects.Value → Option (Outcome State Bool)
  | .object i => Outcome.after (get x.getter h i matchKey (.object i) 3) fun v t =>
    some (.normal (if v = .undef then decide (x.receiver = i) else Properties.truthy v),t)
  | _ => some (.normal false,h)

def Site.sources (x : Site) (h : World) (i : ObjectId) :=
  if i = x.receiver then current h else none

def Site.strings (x : Site) : Strings.Ops State :=
  let conversion := {StringScripts.conversion with
    callable := fun _ fn => decide (fn = .object x.fn),call := x.call}
  {StringScripts.operations with conversion, isRegExp := x.isRx}

def accepts (s f : Text) := (parseSource s).isSome && decide (f = [121])

def Site.intrinsic (x : Site) : RegExpConstructor.Ops State :=
  {RegExpMatch.nativeOps x.scope x.receiver none with strings := x.strings, accepts}

def Site.clone (x : Site) : RegExpMatch.Construct := fun h c i f =>
  if c = StringMatchIterator.ctor ∧ i = x.receiver then
    runOn x.intrinsic x.sources h i f
  else none

def Site.exec (m : Matcher) := RegExpParts.execute [] (m.pattern.bind parseSource) m

def Site.ops (x : Site) : RegExpSplit.Ops State :=
  let r := RegExpMatch.operations x.scope none x.clone
  ⟨{r with strings := x.strings}, exec,1,RegExpParts.budget,512⟩

theorem cloned {x : Site} (ok : x.clone h c i f = some out) :
    c = StringMatchIterator.ctor ∧ i = x.receiver ∧
    BuiltOn x.intrinsic x.sources h i f out := by
  unfold Site.clone at ok
  split at ok
  next yes => exact ⟨yes.1,yes.2,runOn_iff.mp ok⟩
  next => cases ok

theorem selected {x : Site}
    (read : Get x.getter h x.receiver matchKey (.object x.receiver) 3 (.normal v,t))
    (known : current t = some s) :
    x.clone h StringMatchIterator.ctor x.receiver f = some out ↔
      RegExpConstructor.Constructed x.intrinsic f (.primitive (.text s)) t out := by
  have source : x.sources t x.receiver = some s := by
    rw [Site.sources,ite_eq_left rfl];exact known
  have query : x.intrinsic.strings.isRegExp h (.object x.receiver) =
      some (.normal (if v = .undef then decide (x.receiver = x.receiver) else Properties.truthy v),t) := by
    change x.isRx h (.object x.receiver) = _
    rw [Site.isRx,get_iff.mp read];rfl
  rw [Site.clone,ite_eq_left ⟨rfl,rfl⟩,RegExpConstructor.after_query query source,
    RegExpConstructor.construct_iff]

theorem isolated (ok : parseSource s = some p) (j : ObjectId) (u : World)
    (i : ObjectId) (z arg : Text) :
    let m := ready j s p.flags
    let t := writeSource u z
    i ≠ j →
    current t = some z ∧ m.pattern = some s ∧
    ((m.pattern.bind parseSource).bind (fun q => q.code m i)) = none ∧
    (Site.exec m).builtin t j arg =
      RegExpCore.builtin (RegExpThrow.ops []) (p.code m) t j arg := by
  intro m t ne
  have saved : m.pattern.bind parseSource = some p := ok
  have shape := (parsed ok).1
  have fixed : m = ready j p.pattern p.flags := by rw [shape]
  refine ⟨rfl,rfl,?_,?_⟩
  · rw [saved]
    change p.code m i = none
    apply ite_eq_right
    intro both
    exact ne both.1.symm
  · rw [Site.exec,saved,fixed]
    exact (RegExpParts.sticky_execution [] p j t arg).2

end JsProof.Test262.RegExpCompileSplit
