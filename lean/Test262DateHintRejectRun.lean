import Test262DateHintInput

/-!
Each throw allocates a fresh TypeError. A subsequent statement uses
the extended world. Invalid hints and primitive receivers do not
observe user-defined conversion hooks, even for object arguments.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateHintReject
open Objects Objects.Dates
open Values (Text Datum)
open GeneratorMeta (V str ascii)
open DateHintRealm (realm Captured Loaded Bound)

inductive Call where
  | member (hint : Hint)
  | applied (receiver : Datum) (hint : Text)
  deriving Lean.ToExpr

structure Row where
  action : Call
  typeError : Bool
  deriving Lean.ToExpr

structure Program where
  millis : Option Nat
  expected : Text
  rows : List Row
  deriving Lean.ToExpr

inductive Binding : Option Nat → Option ObjectId → W → Prop where
  | none : Binding none none w
  | some : DateRealm.Holds realm w i (Epoch.clip (Int.ofNat n)) → Binding (some n) (some i) w

theorem Binding.keep {n i w u} (b : Binding n i w) (ext : w.extendsHeap u) :
    Binding n i u := by
  cases b with
  | none => exact .none
  | some held =>
    obtain ⟨node,preserved⟩ := ext.2 _ _ held.node
    exact .some ⟨node,preserved.trans held.slot,held.valid⟩

inductive Starts : Option Nat → Option ObjectId → W → Prop where
  | inherited : Captured initial.heap → Starts none none initial
  | member : DateRealm.Created realm initial (Epoch.clip (Int.ofNat n)) i t →
      Bound t i → Starts (some n) (some i) t

theorem beginRun (n : Option Nat) :
    ∃ i w, Starts n i w ∧ Live w ∧ Binding n i w := by
  cases n with
  | none => exact ⟨_,_,.inherited initial_live.ready.captured,initial_live,.none⟩
  | some k =>
    obtain ⟨i,t,created⟩ := DateRealm.create initial_live.ready.base (Epoch.clipped k)
    have live := initial_live.keep created.extendsOld
    exact ⟨_,_,.member created (live.ready.bound created.holds),live,.some created.holds⟩

inductive Evaluate (w : W) : Option ObjectId → Call → V → V → W → Prop where
  | member : Bound w i → Argument w a v t →
      Evaluate w (some i) (.member a) (.object i) v t
  | applied : Captured w.heap → Loaded w.heap →
      Evaluate w none (.applied x h) (.primitive x) (.primitive (.text h)) w

inductive Steps (i : Option ObjectId) : W → List Row → W → Prop where
  | nil : Steps i w [] w
  | cons : Evaluate w i c self hint u →
      (∀ ops, ToPrimitive.run ops u.heap self hint = some (.typeError,u.heap)) →
      DateRealm.Caught realm u t → Steps i t rows last →
      Steps i w (⟨c,true⟩::rows) last

def accepts (n : Option Nat) : Call → Bool
  | .member a => n.isSome && invalid a
  | .applied _ _ => n.isNone

theorem actual {n i w c} (live : Live w) (binding : Binding n i w)
    (ok : accepts n c = true) :
    ∃ self hint u, Evaluate w i c self hint u ∧ w.extendsHeap u ∧
      ∀ ops, ToPrimitive.run ops u.heap self hint = some (.typeError,u.heap) := by
  cases binding with
  | none =>
    cases c with
    | member => cases ok
    | applied x s => exact ⟨_,_,_,.applied live.ready.captured live.ready.loaded,w.refl,
        ToPrimitive.early w.heap (v := .primitive x) trivial _⟩
  | some held =>
    cases c with
    | applied => cases ok
    | member a =>
      obtain ⟨_,u,got,ext,bad⟩ := evaluated live (a := a) ok
      exact ⟨_,_,_,.member (live.ready.bound held) got,ext,ToPrimitive.unsupported u.heap _ bad⟩

def check (p : Program) : Bool :=
  decide (p.expected = ascii "function") &&
    p.rows.all (fun r => r.typeError && accepts p.millis r.action)

theorem executes {n i w rows} (live : Live w) (binding : Binding n i w)
    (ok : List.all rows (fun r : Row => r.typeError && accepts n r.action) = true) :
    ∃ t, Steps i w rows t ∧ w.extendsHeap t := by
  induction rows generalizing w with
  | nil => exact ⟨_,.nil,w.refl⟩
  | cons row rest ih =>
    obtain ⟨c,e⟩ := row
    rw [List.all_cons,Bool.and_eq_true,Bool.and_eq_true] at ok
    obtain ⟨⟨rfl,good⟩,tail⟩ := ok
    obtain ⟨_,_,u,evaluated,ext,run⟩ := actual live binding good
    obtain ⟨t,caught,more⟩ := DateRealm.caught (live.keep ext).ready.base
    have step := World.append ext more
    obtain ⟨_,later,done⟩ := ih (live.keep step) (binding.keep step) tail
    exact ⟨_,.cons evaluated run caught later,World.append step done⟩

def Verified (p : Program) :=
  IntrinsicType.typeOf realm.calls (.object DateHintRealm.method) =
    (.primitive (.text p.expected) : V) ∧
  ∃ i w t, Starts p.millis i w ∧ Steps i w p.rows t ∧ Binding p.millis i t

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  obtain ⟨name,rows⟩ := Bool.and_eq_true _ _ |>.mp ok
  obtain ⟨_,_,starts,live,binding⟩ := beginRun p.millis
  obtain ⟨_,steps,ext⟩ := executes live binding rows
  exact ⟨by rw [of_decide_eq_true name];rfl,_,_,_,starts,steps,binding.keep ext⟩

end JsProof.Test262.DateHintReject
