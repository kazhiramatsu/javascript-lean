import Test262SmClassLabelsState

/-!
The testName branches perform different observations. In uses ordinary search without reading a value. Reading desc.get is distinct from calling desc.get() with the descriptor as this. A method is callable exactly on a represented closure identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassLabels
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SmSuperSpread (cls)

open SmSuperDispatch (number)

open Objects.Iteration
open SmClassMembers (Entry Constructor Definition Body Defined define define_iff dataFn dataFn_iff held same endCheck)
open SmClassMembers (Closure)


open IntrinsicOwn (Part)

def returned (b : Bodies) (f : Nat) : Option V :=
  match find f b with
  | some (.getter _ value) => some (.primitive (.text value))
  | _ => none

def getters (b : Bodies) : Calls Unit := fun f receiver args h =>
  match receiver,args,returned b f with
  | .object _,[],some v => (.normal v,h)
  | _,_,_ => (.typeError,h)

theorem pureGet {b h x d out} (ok : Read (getters b) h x d out) : out.2 = h := by
  cases ok <;> try rfl
  unfold getters
  split <;> rfl

theorem read_only {b h i k fuel v t}
    (ok : Get (getters b) h i k (.object i) fuel (.normal v,t)) : t = h := by
  obtain ⟨_,_,r⟩ := ok
  exact pureGet r

theorem dispatch {b f v} (hit : returned b f = some v) (i : Nat) (h : Store) :
    getters b f (.object i) [] h = (.normal v,h) := by
  unfold getters
  rw [hit]

def Claim.wanted (c : Claim) : V := c.expected.elim .undef (fun t => .primitive (.text t))

inductive Expected where
  | value (v : V)
  | function

def Claim.target (c : Claim) :=
  if c.callable then Expected.function else .value c.wanted

def compare (b : Bodies) (v : V) : Expected → Bool
  | .value w => HarnessSelf.equal v w
  | .function => match v with
    | .object f => (find f b).isSome
    | _ => false

def Compared (b : Bodies) (v : V) : Expected → Prop
  | .value w => v = w
  | .function => ∃ f m, v = .object f ∧ find f b = some m

theorem compare_iff {b v expected} : compare b v expected = true ↔ Compared b v expected := by
  cases expected with
  | value w => exact HarnessSelf.same_iff v w
  | function =>
    constructor
    · intro ok
      cases v with
      | object f =>
        change (find f b).isSome = true at ok
        cases eq : find f b with
        | none => rw [eq] at ok;cases ok
        | some m => exact ⟨f,m,rfl,eq⟩
      | _ => cases ok
    · rintro ⟨f,m,rfl,eq⟩
      change (find f b).isSome = true
      rw [eq]
      rfl

inductive Test where
  | contains (k : Part) (expected : Bool)
  | data (k : Part) (expected : Expected)
  | invoke (v : V)

def Claim.plan (c : Claim) : List Test :=
  if c.hasValue then
    [.contains .value true,.data .value c.target,
      .data .enumerable (.value (flag false)),.data .configurable (.value (flag true)),.contains .getter false,.contains .setter false]
  else
    [.contains .value false,.contains .getter true,
      if c.getter then .invoke c.wanted else .data .getter (.value .undef),
      .data .enumerable (.value (flag false)),.data .configurable (.value (flag true)),
      .contains .setter true,
      .data .setter (if c.setter then .function else .value .undef),
      .data .enumerable (.value (flag false)),.data .configurable (.value (flag true))]

def Claim.absent (c : Claim) := !c.hasValue && !c.getter && !c.setter
def Claim.count (c : Claim) := if c.absent then 2 else 1 + c.plan.length

theorem counts (c : Claim) : c.count = if c.absent then 2 else if c.hasValue then 7 else 10 := by
  unfold Claim.count
  cases e : c.absent <;> cases h : c.hasValue <;> simp only [Claim.plan,h] <;> rfl

def perform (b : Bodies) (h : Store) (i : Nat) : Test → Option Unit
  | .contains k present => do
    let found ← search h i k.key h.nodes.length
    guard (decide (found.isSome = present))
  | .data k expected => do
    let v ← Indexed.read h i k.key
    guard (compare b v expected)
  | .invoke v => do
    let f ← dataFn h i Part.getter.key
    let w ← returned b f
    guard (HarnessSelf.equal w v)

def Performed (b : Bodies) (h : Store) (i : Nat) : Test → Prop
  | .contains k present => ∃ hit, Search h i k.key h.nodes.length hit ∧ hit.isSome = present
  | .data k expected => ∃ v, Indexed.read h i k.key = some v ∧ Compared b v expected
  | .invoke v => ∃ f, Indexed.read h i Part.getter.key = some (.object f) ∧ returned b f = some v

theorem perform_iff {b h i x} : perform b h i x = some () ↔ Performed b h i x := by
  cases x with
  | contains k present =>
    constructor
    · intro ok
      obtain ⟨hit,found,check⟩ := unpack ok
      exact ⟨hit,search_iff.mpr found,of_decide_eq_true (guarded check)⟩
    · rintro ⟨hit,found,rfl⟩
      exact repack (search_iff.mp found) (held (decide_eq_true rfl))
  | data k expected =>
    constructor
    · intro ok
      obtain ⟨v,read,check⟩ := unpack ok
      exact ⟨v,read,compare_iff.mp (guarded check)⟩
    · rintro ⟨v,read,comp⟩
      exact repack read (held (compare_iff.mpr comp))
  | invoke v =>
    constructor
    · intro ok
      obtain ⟨f,read,a⟩ := unpack ok
      obtain ⟨w,value,check⟩ := unpack a
      cases (HarnessSelf.same_iff _ _).mp (guarded check)
      exact ⟨f,dataFn_iff.mp read,value⟩
    · rintro ⟨_,read,value⟩
      exact repack (dataFn_iff.mpr read) (repack value (held ((HarnessSelf.same_iff _ _).mpr rfl)))

theorem Performed.getter {b h i v} (ok : Performed b h i (.invoke v)) :
    ∃ f, Get (getters b) h i Part.getter.key (.object i) h.nodes.length (.normal (.object f),h) ∧
      getters b f (.object i) [] h = (.normal v,h) := by
  obtain ⟨f,got,result⟩ := ok
  exact ⟨f,Indexed.get_data got _,dispatch result _ _⟩

def performAll (b : Bodies) (h : Store) (i : Nat) : List Test → Option Unit
  | [] => some ()
  | x::xs => do
    let () ← perform b h i x
    performAll b h i xs

theorem all_iff {b h i xs} :
    performAll b h i xs = some () ↔ ∀ x ∈ xs, Performed b h i x := by
  induction xs with
  | nil =>
    constructor
    · intro _ _ m;cases m
    · intro _;rfl
  | cons x xs ih =>
    constructor
    · intro ok
      obtain ⟨⟨⟩,one,rest⟩ := unpack ok
      intro y m
      cases m with
      | head => exact perform_iff.mp one
      | tail _ yes => exact ih.mp rest y yes
    · intro ok
      exact repack (perform_iff.mpr (ok x (.head _)))
        (ih.mpr (fun y yes => ok y (.tail _ yes)))

end JsProof.Test262.SmClassLabels
