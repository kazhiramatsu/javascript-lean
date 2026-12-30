import Test262SmClassConstructGenerate

/-!
Default constructor prototype reads and fresh receiver allocation. Invoke only a matching installed method on its recorded home. The getter path accepts an empty argument list and the original receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassConstruct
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
abbrev classId := 15

def instantiate (h : Store) : Option (Nat × Store) := do
  let (.normal (.object x),t) ← FunctionNew.Base.construct deny FunctionNew.noop 0 classId h.nodes.length h
    | none
  pure (x,t)

abbrev Created (h : Store) (x : Nat) (t : Store) :=
  FunctionNew.Base.Constructed deny FunctionNew.noop 0 classId h.nodes.length h (.normal (.object x),t)

theorem instantiate_iff {h x t} : instantiate h = some (x,t) ↔ Created h x t := by
  constructor
  · intro ok
    obtain ⟨⟨v,_⟩,entry,done⟩ := unpack ok
    cases v with
    | normal y =>
      cases y <;> cases done
      exact FunctionNew.Base.construct_iff.mp entry
    | _ => cases done
  · intro done;exact repack (FunctionNew.Base.construct_iff.mpr done) rfl

theorem Created.inherited {h x t} (ok : Created h x t)
    (hit : Indexed.read h classId (key "prototype") = some (.object p)) :
    h.node x = none ∧ t.node x = some {prototype:=some p} ∧
      ∀ j o, h.node j = some o → t.node j = some o := by
  have made := FunctionNew.Base.construct_iff.mpr ok
  unfold FunctionNew.Base.construct at made
  rw [get_iff.mp (Indexed.get_data hit deny)] at made
  cases made
  exact ⟨h.allocate_fresh {prototype:=some p},h.node_allocate _,
    fun _ _ old => Heap.allocate_preserves old _⟩

def bodyOf (env : List Closure) (f i : Nat) (k : ClassStatic.Kind) : Option Nat := do
  let code ← env.find? (fun c => c.id == f)
  guard (code.id = f ∧ code.home = i ∧ code.element.kind = k)
  let .literal n := code.element.code | none
  pure n

def Found (env : List Closure) (f i : Nat) (k : ClassStatic.Kind) (n : Nat) :=
  ∃ code, env.find? (fun c => c.id == f) = some code ∧ code.id = f ∧ code.home = i ∧
    code.element.kind = k ∧ code.element.code = .literal n

theorem given {P : Prop} [Decidable P] {u : Unit} (ok : (guard P : Option Unit) = some u) : P := by
  unfold guard at ok
  split at ok
  · assumption
  · cases ok

theorem bodyOf_iff {cs f i k n} : bodyOf cs f i k = some n ↔ Found cs f i k n := by
  constructor
  · intro ok
    obtain ⟨c,located,step⟩ := unpack ok
    obtain ⟨_,check,ran⟩ := unpack step
    obtain ⟨id,home,kind⟩ := given check
    cases code : c.element.code <;> rw [code] at ran <;> cases ran
    exact ⟨c,located,id,home,kind,code⟩
  · rintro ⟨c,hit,id,home,kind,code⟩
    refine repack hit (repack (held ⟨id,home,kind⟩) ?_)
    rw [code];rfl

def invoke (cs : List Closure) (h : Store) (x i : Nat) (keyName : String) (k : ClassStatic.Kind) :
    Option (Nat × Nat) := do
  let f ← dataFn h x (key keyName)
  let n ← bodyOf cs f i k
  pure (f,n)

def Invoked (cs : List Closure) (h : Store) (x i : Nat) (keyName : String) (k : ClassStatic.Kind)
    (f n : Nat) :=
  Indexed.read h x (key keyName) = some (.object f) ∧ Found cs f i k n

theorem invoke_iff {cs h x i k kind f n} : invoke cs h x i k kind = some (f,n) ↔
    Invoked cs h x i k kind f n := by
  constructor
  · intro ok
    obtain ⟨_,tag,a⟩ := unpack ok
    obtain ⟨_,ref,b⟩ := unpack a
    cases b
    exact ⟨dataFn_iff.mp tag,bodyOf_iff.mp ref⟩
  · rintro ⟨tag,found⟩
    exact repack (dataFn_iff.mpr tag) (repack (bodyOf_iff.mpr found) rfl)

theorem Invoked.receiver {cs h x i k kind f n} (ok : Invoked cs h x i k kind f n) :
    Get deny h x (key k) (.object x) h.nodes.length (.normal (.object f),h) ∧
    (∀ box global, ArrayCallback.bindThis box global true h (.object x) = some (.object x,h)) :=
  ⟨Indexed.get_data ok.1 deny,fun _ _ => rfl⟩

def getters (cs : List Closure) (x : Nat) : Calls Unit := fun f recv args h =>
  match recv,args,bodyOf cs f 14 .getter with
  | .object i,[],some n => if x = i then (.normal (num n),h) else (.typeError,h)
  | _,_,_ => (.typeError,h)

theorem getter {cs f n x h} (selected : Found cs f 14 .getter n) :
    getters cs x f (.object x) [] h = (.normal (num n),h) := by
  unfold getters
  rw [bodyOf_iff.mpr selected]
  change (if x = x then _ else _) = _
  rw [ite_eq_left rfl]

end JsProof.Test262.SmClassConstruct
