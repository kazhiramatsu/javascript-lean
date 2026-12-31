import Test262SmTypedOwnSort
import Test262SmTypedAccessorRealm
import Test262MethodExtensions

/-!
The three positive indexOf checks on %TypedArray%.prototype follow from own descriptors for any valid order and any extra keys within the array limit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedOwn
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)

open SmSuperSpread (cls number)
open SmClassEnvironments (throws)

open SmIntrinsicError (Checked Ready next)
open Values (Number Datum)
open TypedArrayStates (target targetId bufferId)
open TypedArraySetup (Request)
open TypedArrays (Capacity)
open TypedArrayFamily (projection address)
open TypedArrayStates (Layout callbackId)
open TypedArrays (Element)
open SmTypedLoop (Visits)
open Objects.Iteration
open TryCatch (World)

open SmTypedShell (Ctor Group roster)


open Enumerate (stringsOf ordinary Enumerates Created ContainsAt names_created)
open TypedArrayBrands (Entry resolve)
open GeneratorMeta (hidden)
open SmTypedShell (realm)

def project (e : Entry) : Option (Key × Descriptor) :=
  match e.site with
  | .prototype => some (hidden e.key (.object e.id) true)
  | .getter =>
    let k := if e.key = "[Symbol.toStringTag]" then Key.symbol 1 else key e.key
    some (k,.accessor (some e.id) none false true)
  | _ => none

-- One possible order for initializing the abstract prototype. Accessors
-- contribute keys without invoking their getters. The symbol for the values
-- iterator aliases its method, but never appears in getOwnPropertyNames.
def parent : Objects.Object :=
  { properties := hidden "constructor" (.object TypedArrayBrands.abstractId) true ::
      TypedArrayBrands.entries.filterMap project ++ [(Key.symbol 0,.data (.object 35) true false true)] }

inductive Query where
  | copyWithin | subarray | set
  deriving DecidableEq, Lean.ToExpr

def Query.entry : Query → Entry
  | .copyWithin => ⟨4,.prototype,"copyWithin",2,.validate⟩
  | .subarray => ⟨27,.prototype,"subarray",2,.slot⟩
  | .set => ⟨23,.prototype,"set",1,.slot⟩

def Query.units (q : Query) := ascii q.entry.key

def Has (o : Objects.Object) (q : Query) :=
  o.own (.string q.units) = some (.data (.object q.entry.id) true false true)

theorem available (q : Query) :
    resolve .prototype q.entry.key = some q.entry ∧ Has parent q ∧
    TypedArrayFamily.field .prototype (.named q.entry.key) = none ∧
    TypedArrayFamily.shared .prototype (.named q.entry.key) =
      some (.data (.object q.entry.id) true false true) := by
  have hit : resolve .prototype q.entry.key = some q.entry := by cases q <;> rfl
  exact ⟨hit,by cases q <;> rfl,TypedArrayStates.method_link hit⟩

def Found (h : Store) (i : Nat) (q : Query) :=
  ∃ a n, h.node i = some a ∧ ContainsAt a q.units n ∧
    (Number.ofNat n).ge (Number.ofNat 0) = true

theorem observed {o : Objects.Object} {f : Arrays.Factory Unit} {h t : Store}
    {i : Nat} {q : Query} (made : Created f h (stringsOf true o) i t) (has : Has o q) :
    Found t i q := by
  have known : (o.own (.string q.units)).isSome = true := by rw [has];rfl
  obtain ⟨a,n,node,_,first⟩ := made.present known
  exact ⟨a,n,node,first,by rw [Number.natural_ge_bound _ (by decide)]; exact decide_eq_true (Nat.zero_le n)⟩

def Scanned (o : Objects.Object) :=
  ∀ h : Store, ∀ id, h.node id = some o →
    ∀ f : Arrays.Factory Unit, ∀ call box,
      ∃ out j, Enumerates (ordinary f call box) h .names (.object id) out ∧
        out.result = .normal j ∧ Created f h (stringsOf true o) j out.heap ∧
        ∀ q : Query, Found out.heap j q

theorem scanned {o : Objects.Object} (small : (stringsOf true o).length ≤ Arrays.maxLength)
    (has : ∀ q, Has o q) : Scanned o := by
  intro h id node f call box
  obtain ⟨out,j,steps,done,made⟩ := names_created node small f call box
  exact ⟨out,j,steps,done,made,fun q => observed made (has q)⟩

def seed : Ctor := ⟨.int8,false⟩
def base := realm seed

structure Start : Prop where
  root : SmTypedAccessor.Roots .int8
  int8Parent : (SmTypedShell.functionObject seed).prototype = some 2
  distinct : HarnessSelf.equal (.object 2) (.object 1) = false
  functionParent : ∃ o, base.node 2 = some o ∧ o.prototype = some 1
  methods : ∀ q, Has parent q
  result : Scanned parent

theorem begun : Start := by
  have held := fun q => (available q).2.1
  exact ⟨SmTypedAccessor.roots _,rfl,rfl,⟨GeneratorMeta.fn 1 "TypedArray" 0
    [GeneratorMeta.link 3 false,(key "from",SmTypedShell.fromDescriptor)],rfl,rfl⟩,held,
    scanned (by decide) held⟩

end JsProof.Test262.SmTypedOwn
