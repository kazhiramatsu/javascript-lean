import Test262RegExpMatchDepthPair

/-! Preserve the actual groups object for every member lookup and
destructive descriptor verification on the same lexical binding. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpMatchDepth
open Objects
open Values (Text Datum)
open StringScripts (World State proto getter)
open RegExpMeasured (Literal evaluate Evaluated evaluated)
open TopLevel (Env)
open PrimitiveHome (key)

open RegExpGroupView (Bound bound)
open RegExpPairKeys (property Property property_ok)
open RegExpResultProbe (Flags verify VerifiedAt verified_at)

inductive Query where
  | named (a b : Nat) (k : Text)
  | probe (k : Text) (flags : Flags)
  deriving Lean.ToExpr

def observe (g : ObjectId) (h : World) : Query → Option World
  | .named a b k => pair h a b (.saved g k)
  | .probe k flags => verify h g k flags

inductive Observed (g : ObjectId) (h : World) : Query → World → Prop where
  | named : Pair h a b (.saved g k) t → Observed g h (.named a b k) t
  | probe : VerifiedAt h g k f t → Observed g h (.probe k f) t

def loop (g : ObjectId) : World → List Query → Option World
  | h,[] => some h
  | h,q::qs => (observe g h q).bind fun u => loop g u qs

inductive Seen (g : ObjectId) : World → List Query → World → Prop where
  | nil : Seen g h [] h
  | more : Observed g h q u → Seen g u qs t → Seen g h (q::qs) t

theorem seen (ok : loop g h qs = some t) : Seen g h qs t := by
  induction qs generalizing h with
  | nil => cases ok;exact .nil
  | cons q rest ih =>
    obtain ⟨_,hit,more⟩ := Assign.bind_some_iff.mp ok
    refine .more ?_ (ih more)
    cases q with
    | named => exact .named (paired hit)
    | probe => exact .probe (verified_at hit)

def block (name : String) (e : RegExpMeasured.Expr) (qs : List Query) : Option World := do
  let env ← RegExpTrack.start initial false [name]
  let (g,h) ← property initial (.call e)
  let _ ← env.initialize (key name) (.object g)
  loop g h qs

def Block (name : String) (e : RegExpMeasured.Expr) (qs : List Query) (t : World) :=
  ∃ env g h b, (∀ strict, RegExpTrack.Started initial strict false [name] env) ∧
    Property initial (.call e) g h ∧ (∀ strict, Bound strict env name g b) ∧ Seen g h qs t

theorem block_ok (ok : block name e qs = some t) : Block name e qs t := by
  obtain ⟨env,scope,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨g,h⟩,read,more⟩ := Assign.bind_some_iff.mp more
  obtain ⟨b,init,steps⟩ := Assign.bind_some_iff.mp more
  exact ⟨env,g,h,b,fun strict => RegExpTrack.started strict scope,property_ok read,
    fun strict => bound strict init,seen steps⟩


end JsProof.Test262.RegExpMatchDepth
