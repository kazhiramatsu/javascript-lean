import Test262EntryArrayKey
import ObjectEnumerateOrdinary

/-! Assertions inspect the returned object, including the distinction
between enumerable own strings and all own strings. Result arrays are
fresh and immediately discarded after their only observation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.EntryArray
open Objects
open Objects.Iteration

def factory : Arrays.Factory State := ⟨some arrayProto,fun _ s => s⟩

def enumerate (init : Init) := Enumerate.ordinary factory (invoke init) (fun _ _ => none)

def listed (o : Object) (allNames : Bool) : List V :=
  o.ownKeys.filterMap (if allNames then Enumerate.onlyNames else Enumerate.visible o)

def method (allNames : Bool) : Enumerate.Method :=
  if allNames then .names else .enumerable .keys

theorem enumeration {h : Store} (init : Init) (allNames : Bool) (node : h.node i = some o)
    (allocated : Enumerate.create factory h (listed o allNames) = some (j,t)) :
    ∃ trace, Enumerate.Enumerates (enumerate init) h (method allNames) (.object i)
      ⟨.normal j,t,trace ++ [.array (listed o allNames) j]⟩ := by
  cases allNames with
  | true =>
    refine ⟨[.effect (.keys i (.normal o.ownKeys))],Enumerate.run_iff.mp ?_⟩
    change Enumerate.run (Enumerate.ordinary _ _ _) _ .names _ = _
    rw [Enumerate.names node,Enumerate.observed]
    change (Enumerate.create factory h (listed o true)).map _ = _
    rw [allocated];rfl
  | false =>
    refine ⟨.effect (.keys i (.normal o.ownKeys)) :: Enumerate.queries o i o.ownKeys,
      Enumerate.run_iff.mp ?_⟩
    change Enumerate.run (Enumerate.ordinary _ _ _) _ (.enumerable .keys) _ = _
    rw [Enumerate.keys node,Enumerate.observed]
    change (Enumerate.create factory h (listed o false)).map _ = _
    rw [allocated];rfl

def listTest (h : Store) (i : ObjectId) (allNames : Bool) (test : List V → Bool) : Bool :=
  match h.node i with
  | none => false
  | some o =>
    let items := listed o allNames
    (Enumerate.create factory h items).isSome && test items

def Listed (init : Init) (h : Store) (i : ObjectId) (allNames : Bool)
    (test : List V → Bool) : Prop :=
  ∃ items j t trace, Enumerate.Enumerates (enumerate init) h (method allNames) (.object i)
    ⟨.normal j,t,trace ++ [.array items j]⟩ ∧ test items = true

theorem list_checked (init : Init) (yes : listTest h i allNames test = true) :
    Listed init h i allNames test := by
  unfold listTest at yes
  cases node : h.node i with
  | none => rw [node] at yes; cases yes
  | some o =>
    rw [node] at yes
    obtain ⟨found,ok⟩ := Bool.and_eq_true_iff.mp yes
    cases built : Enumerate.create factory h (listed o allNames) with
    | none => rw [built] at found; cases found
    | some pair =>
      obtain ⟨j,t⟩ := pair
      obtain ⟨trace,ran⟩ := enumeration init allNames node built
      exact ⟨_,j,t,trace,ran,ok⟩

def equalNames (xs : List Values.Text) (values : List V) :=
  decide (values = xs.map (fun s => .primitive (.text s)))

def observe (support : Support) (h : Store) (i : ObjectId) : Test → Bool
  | .read key value => (Indexed.read h i key).any (Test262.Properties.same value)
  | .prototype => (h.node i).any (fun o => decide (o.prototype = some root))
  | .count n => listTest h i false (fun values => values.length == n)
  | .names xs => decide (support = .compare) && listTest h i true (equalNames xs)

def Observed (init : Init) (support : Support) (h : Store) (i : ObjectId) : Test → Prop
  | .read key value => ∃ v, Get (invoke init) h i key (.object i) h.nodes.length (.normal v,h) ∧
      Test262.Properties.same value v = true
  | .prototype => ∃ o, h.node i = some o ∧ o.prototype = some root
  | .count n => Listed init h i false (fun values => values.length == n)
  | .names xs => support = .compare ∧ Listed init h i true (equalNames xs)

theorem observed (init : Init) (ok : observe support h i test = true) :
    Observed init support h i test := by
  cases test with
  | read key value =>
    rw [observe] at ok
    cases eq : Indexed.read h i key with
    | none => rw [eq] at ok; cases ok
    | some v => rw [eq] at ok; exact ⟨v,Indexed.get_data eq _,ok⟩
  | prototype =>
    rw [observe] at ok
    cases eq : h.node i with
    | none => rw [eq] at ok; cases ok
    | some o => rw [eq] at ok; exact ⟨o,eq,of_decide_eq_true ok⟩
  | count => exact list_checked init ok
  | names =>
    obtain ⟨flag,ok⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨of_decide_eq_true flag,list_checked init ok⟩

def verifyStore (h : Store) (i : ObjectId) (name : String) : DescriptorScripts.Store :=
  ⟨h.nodes,{locals := [(name,.object i)]}⟩

end JsProof.Test262.EntryArray
