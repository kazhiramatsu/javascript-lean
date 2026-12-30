import Test262StringProtocolOverrideObserve
import Test262RegExpModifierCreate

/-! For a string pattern the 2025 protocol still inspects the
String prototype. The newer protocol skips this read. When it is
absent both paths continue to RegExpCreate. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.StringProtocolOverride
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto getter)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpIterator (globalId functionPrototype)
open RegExpSymbolCall (binding)
open RegExpTemplate (text)
open PrimitiveHome (key)
open RegExpLiveCursor (place Placed placed)
open RegExpCursorStore (number declare Declared declared)
open Objects.Strings
open RegExpProtocol (Kind)
open StringNormalArgument (method found)
open RegExpModifier (Source Entered entered createRx)

def ownSite (p : Program) (i : ObjectId) := Site.mk p.counter p.first.body i (i+1)

def direct (p : Program) (i : ObjectId) (h : World) : Option World := do
  let a := p.first.action
  let t ← method (site p.kind) h (text a.subject)
  guard <| (here p.target i).check t
  let (v,u) ← send p.kind (ownSite p i) a t
  observe p.counter a.observe u v

def Direct (p : Program) (i : ObjectId) (h t : World) :=
  ∃ a b v, StringMethodLoan.Resolved (site p.kind) h (text p.first.action.subject) a ∧
    (here p.target i).Read a ∧ Sent p.kind (ownSite p i) p.first.action a v b ∧
    Observed p.counter p.first.action.observe b v t

theorem direct_ok (ok : direct p i h = some u) : Direct p i h u := by
  obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,c,d⟩ := Assign.bind_some_iff.mp b
  obtain ⟨⟨_,_⟩,e,f⟩ := Assign.bind_some_iff.mp d
  exact ⟨_,_,_,found a,Lookup.read (GeneratorMeta.guarded c),sent e,observed f⟩

-- Restrict the witness to a failed ordinary lookup. In particular
-- this excludes getters with an undefined result and visible effects.
def missing (k : RegExpProtocol.Kind) (h : World) :=
  match Objects.search h StringCalls.origin k.key 3 with
  | some none => true
  | _ => false

theorem primitive_absent (miss : missing k h = true) (q : Text) :
    Get getter h StringCalls.origin k.key (text q) 3 (.normal .undef,h) := by
  unfold missing at miss
  split at miss
  next ok => exact ⟨none,search_iff.mpr ok,.absent⟩
  next => cases miss

theorem fallback (miss : missing k h = true) (q : Text) (s : Site) (a : Action)
    (edition : Protocol.Edition) :
    Protocol.Executed edition (ops s) (input k a (text q)) h (.normal none,h) := by
  have got := get_iff.mp (primitive_absent miss q)
  have read : Protocol.getV (ops s) h (input k a (text q)) = some (.normal .undef,h) := by
    change Objects.get getter h StringCalls.origin
      (.symbol (StringEdition.symbol (protocol k).hook)) (text q) 3 = _
    rw [symbol]
    exact got
  cases edition with
  | tc39_3009 => rfl
  | es2025 =>
    change Protocol.Fetched _ _ _ _
    exact .normal read (.absent rfl)

def source (q : Text) : Source := ⟨⟨q,none⟩,false⟩

def make (k : RegExpProtocol.Kind) (a : Action) (q : Text) (h : World) :
    Option (ObjectId × World) := do
  guard (missing k h)
  let (.normal subject,t) ← Strings.toText RegExpSteps.ops.strings h (text a.subject) | none
  guard (decide (subject = a.subject))
  let (_,i,r) ← createRx ⟨t,{}⟩ (source q)
  return (i,r.heap)

def Made (k : RegExpProtocol.Kind) (a : Action) (q : Text)
    (h : World) (i : ObjectId) (u : World) :=
  Get getter h StringCalls.origin k.key (text q) 3 (.normal .undef,h) ∧
  (∀ s edition, Protocol.Executed edition (ops s) (input k a (text q)) h (.normal none,h)) ∧
  ∃ t rule r, Strings.Coerced RegExpSteps.ops.strings h (text a.subject) .string
    RegExpSteps.ops.strings.codec.asText (.normal a.subject,t) ∧
    Entered ⟨t,{}⟩ (source q) rule i r ∧ u = r.heap

theorem made (ok : make k a q h = some (i,u)) : Made k a q h i u := by
  obtain ⟨_,m,b⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,c,d⟩ := Assign.bind_some_iff.mp b
  split at d
  next _ _ eq =>
    cases eq
    obtain ⟨_,e,f⟩ := Assign.bind_some_iff.mp d
    obtain ⟨⟨_,_,_⟩,g,j⟩ := Assign.bind_some_iff.mp f
    cases j
    have yes : _ = a.subject := of_decide_eq_true (GeneratorMeta.guarded e)
    rw [yes] at c
    have miss := GeneratorMeta.guarded m
    exact ⟨primitive_absent miss q,fun s edition => fallback miss q s a edition,_,_,_,Strings.coerce_iff.mp c,entered g,rfl⟩
  next => cases d

end JsProof.Test262.StringProtocolOverride
