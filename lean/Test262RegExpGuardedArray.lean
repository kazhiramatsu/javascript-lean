import Test262RegExpStrictResetRealm
import Test262RegExpContext
import Test262RegExpGroupViewArrays

/-! Retain one non-stateful literal across calls. An explicit literal at
a later call is allocated after the first array argument. The pinned
assert.compareArray helper reads b.length, a.length, and then b[i]
before a[i], with a as the literal array and b the exec result. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpGuarded
open Objects
open Values (Text Datum Number)
open StringScripts (World State)
open Objects.RegExpContext (Rule Term)
open RegExpTemplate (text)
open RegExpSteps (ops)
open RegExpGroupView (factory elements)
open RegExpArray (Pair compare Compared loop Iterated)
open RegExpExecArguments (read Saw)
open Assign (lengthKey)

def getterId := RegExpStrictReset.initial.nodes.length
def displayId := getterId + 1

def initial : World :=
  let h := RegExpStrictReset.initial
  let obj := (h.node StringFlags.prototype).getD {}
  let rx := (obj.put RegExpConstructor.sourceKey (RegExpDisplay.descriptor getterId)).put
    (PrimitiveHome.key "toString") (BoxedBrand.link displayId)
  let fn := StringScripts.proto RegExpIterator.functionPrototype
  let t := h.setNode StringFlags.prototype rx
  {t with nodes := t.nodes ++ [fn,fn]}

def alpha (c : Char) : Bool :=
  ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z')

def plain (name : String) : Option RegExpContext.Literal := do
  guard ((bytes name).all (fun c => alpha c || (bytes "/()[].*+?:-").contains c))
  let p ← RegExpContext.literal name
  guard p.flags.isEmpty
  return p

structure Handle where
  id : ObjectId
  pattern : Rule
  deriving Lean.ToExpr, Repr

def fresh (h : World) (name : String) : Option (Handle × World) := do
  let p ← plain name
  let (i,out) := StringFlags.create ⟨h,{}⟩ p.flags
  return (⟨i,p.rule⟩,out.heap)

def Created (h : World) (name : String) (x : Handle) (t : World) :=
  ∃ p : RegExpContext.Literal, RegExpContext.literal name = some p ∧
    p.flags = [] ∧ p.rule = x.pattern ∧
    p.rule.body.upper ≤ p.rule.count ∧ p.rule.count = p.rule.body.slots.length ∧
    h.node x.id = none ∧ t.node x.id = some StringFlags.literal ∧
    h.allocate StringFlags.literal = (x.id,t)

theorem created (ok : fresh h name = some (x,t)) : Created h name x t := by
  obtain ⟨p,found,done⟩ := Assign.bind_some_iff.mp ok
  cases done
  obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp found
  obtain ⟨q,literal,tail⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,empty,back⟩ := Assign.bind_some_iff.mp tail
  cases back
  have flags : p.flags = [] := by
    cases eq : p.flags with
    | nil => rfl
    | cons => rw [eq] at empty;cases empty
  have bound := RegExpContext.bounded literal
  have alloc := StringFlags.fresh ⟨h,{}⟩ p.flags
  exact ⟨p,literal,flags,rfl,bound.1,bound.2,alloc.1,alloc.2.1,rfl⟩

structure Row where
  expected : List Datum
  other : Option String
  subject : Text
  deriving Lean.ToExpr, Repr

def select (x : Handle) (h : World) : Option String → Option (Handle × World)
  | none => some (x,h)
  | some raw => fresh h raw

def Selected (x : Handle) (h : World) (source : Option String) (y : Handle) (t : World) :=
  match source with
  | none => y = x ∧ t = h
  | some raw => Created h raw y t

theorem selected (ok : select x h src = some (y,t)) : Selected x h src y t := by
  cases src with
  | none => cases ok; exact ⟨rfl,rfl⟩
  | some => exact created ok

def array (x : Handle) (r : Row) (h : World) : Option World := do
  let (a,u) ← Enumerate.create factory h (elements r.expected)
  let (y,v) ← select x u r.other
  let (.normal (some b),t) ← RegExpContext.invoke y.pattern y.id .exec (.text r.subject) v | none
  let pair : Pair := ⟨b,a⟩
  if r.expected.length ≤ Arrays.maxLength && compare t pair lengthKey &&
      read t a lengthKey (.number (.ofNat r.expected.length)) &&
      loop t pair 0 r.expected.length then return t
  none

def ComparedArrays (x : Handle) (r : Row) (h t : World) :=
  ∃ a u y v b, Enumerate.Created factory h (elements r.expected) a u ∧
    Selected x u r.other y v ∧
    RegExpContext.Invoked y.pattern y.id .exec (.text r.subject) v (.normal (some b),t) ∧
    Compared t ⟨b,a⟩ lengthKey ∧ Saw t a lengthKey (.number (.ofNat r.expected.length)) ∧
    Iterated t ⟨b,a⟩ r.expected.length 0

theorem compared (ok : array x r h = some t) : ComparedArrays x r h t := by
  obtain ⟨⟨a,u⟩,built,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨y,v⟩,choice,more⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨answer,w⟩,hit,done⟩ := Assign.bind_some_iff.mp more
  cases answer with
  | typeError | throwValue => cases done
  | normal response =>
    cases response with
    | none => cases done
    | some b =>
      dsimp only at done
      split at done
      next yes =>
        cases done
        obtain ⟨pre,each⟩ := Bool.and_eq_true_iff.mp yes
        obtain ⟨first,size⟩ := Bool.and_eq_true_iff.mp pre
        obtain ⟨small,both⟩ := Bool.and_eq_true_iff.mp first
        have count := RegExpExecArguments.saw size
        exact ⟨a,u,y,v,b,Enumerate.created built,selected choice,RegExpContext.invoked hit,
          RegExpArray.compared both,count,
          RegExpArray.iterated (of_decide_eq_true small) count (Nat.zero_add _) each⟩
      next => cases done

end JsProof.Test262.RegExpGuarded
