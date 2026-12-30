import Test262StringAdvanceIndexCheckpoint

/-! Check each bounded post-test step of the splitter. Preserve both cursors, the original budget and the sticky clone. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 4200000
set_option maxRecDepth 26000
namespace JsProof.Test262.StringAdvanceIndex
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open StringFlags (Realm)
open RegExpTemplate (text)
open RegExpCore (Code Pattern)
open RegExpProtocol (Instance)
open StringProtocolOverride (protocol site)
open StringNormalArgument (method found)
open Objects.Strings
open RegExpSetSite (Literal Entered createRx entered)

theorem again {σ α : Type} (f : PostTest.Step σ α) (n : Nat) (x y z : σ) (v : α)
    (one : f x = some (.again,y))
    (rest : PostTest.run f n y = some (v,z)) : PostTest.run f (n+1) x = some (v,z) := by
  rw [PostTest.run,one]
  exact rest

theorem leave {σ α : Type} (f : PostTest.Step σ α) (n : Nat) (x z : σ) (v : α)
    (one : f x = some (.exit v,z)) : PostTest.run f (n+1) x = some (v,z) := by
  rw [PostTest.run,one]

def canonical (p : Plan) := RegExpFlags.canonical p.literal.flags RegExpFlags.order

def splitter (p : Plan) (u : Ticket) := cloneOps (p.atHeap (restart u))
def splitFlags (p : Plan) := RegExpSplit.sticky (canonical p)
def shadow (p : Plan) (j : ObjectId) :=
  RegExpConstructor.ready j p.literal.pattern (splitFlags p)

def construct (p : Plan) (u : Ticket) :=
  (splitter p u).realm.construct (restart u).heap StringMatchIterator.ctor p.id (splitFlags p)

def newArray (p : Plan) (u w : Ticket) :=
  Objects.RegExpMatches.allocate (splitter p u).prototype (restart w).heap

def splitStep (p : Plan) (u : Ticket) (s : Text) (j a : Nat) :=
  let ops := splitter p u
  let m := shadow p j
  RegExpSplit.step (ops.exec m) (RegExpSplit.request ops s (canonical p) m a Arrays.maxLength)

def splitCursor (t : Ticket) (prev index n : Nat) : RegExpSplit.State State :=
  (⟨prev,index,n⟩,(restart t).heap)

theorem split_complete (p : Plan) (u : Ticket) (s : Text) (j : Nat) (w : Ticket)
    (a : Nat) (y : Ticket) (v : Objects.Value) (t : Ticket) (prev index n : Nat)
    (arg : Strings.toText (splitter p u).realm.strings (restart u).heap (text s) = some (.normal s,(restart u).heap))
    (species : SpeciesConstructor.run (splitter p u).realm.species (restart u).heap p.id =
      some (.normal StringMatchIterator.ctor,(restart u).heap))
    (flags : RegExpFlags.access (splitter p u).realm.species.getter (splitter p u).realm.flagsGetter (splitter p u).realm.species.fuel
      (restart u).heap p.id Protocol.flags = some (.normal (text (canonical p)),(restart u).heap))
    (spell : Strings.toText (splitter p u).realm.strings (restart u).heap (text (canonical p)) =
      some (.normal (canonical p),(restart u).heap))
    (built : construct p u = some (.normal (shadow p j),(restart w).heap))
    (created : newArray p u w = (a,(restart y).heap))
    (nonempty : s.isEmpty = false)
    (ran : PostTest.run (splitStep p u s j a) ((splitter p u).iterations s) (splitCursor y 0 0 0) =
      some (.normal v,splitCursor t prev index n)) :
    evaluate (p.atHeap (restart u)) .split (restart u).heap (text s) =
      some (.normal v,(restart t).heap) := by
  apply evaluate_iff.mpr
  refine Outcome.Follows.normal (Strings.coerce_iff.mp arg)
    (Outcome.Follows.normal (SpeciesConstructor.run_iff.mp species)
      (Outcome.Follows.normal (RegExpFlags.access_iff.mp flags)
        (Outcome.Follows.normal (Strings.coerce_iff.mp spell)
          (Outcome.Follows.normal built (RegExpSplit.collect_iff.mp ?_)))))
  change RegExpSplit.collect (splitter p u) s (canonical p) .undef (shadow p j) (restart w).heap = _
  unfold newArray at created
  rw [RegExpSplit.collect,created]
  change RegExpSplit.start ((splitter p u).exec (shadow p j))
    (RegExpSplit.request (splitter p u) s (canonical p) (shadow p j) a Arrays.maxLength)
    ((splitter p u).iterations s) (restart y).heap = _
  have yes : s ≠ [] := by intro h;subst s;cases nonempty
  apply RegExpSplit.start_iff.mpr
  unfold RegExpSplit.Started
  rw [ite_eq_right (show (RegExpSplit.request (splitter p u) s (canonical p)
    (shadow p j) a Arrays.maxLength).limit ≠ 0 from (show Arrays.maxLength ≠ 0 from by decide))]
  rw [ite_eq_right (show (RegExpSplit.request (splitter p u) s (canonical p)
    (shadow p j) a Arrays.maxLength).subject ≠ [] from yes)]
  exact ⟨_,_,RegExpSplit.loop_iff.mp ran,rfl⟩

end JsProof.Test262.StringAdvanceIndex
