import Test262TemporalConstructorInfinityRealm

/-!
A row consists of its string, its array of closures and its expected strings. Closures remember their source argument by position. The heap projection records their identities and lengths. Their prototypes are not inspected by this fragment.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalConstructorInfinity
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Live)
open TemporalLex (take word arrow string family Reader Tokens)
open TemporalInfinity (Sign mark)
open GeneratorMeta (ascii key V)
open NumberHook (Hook Log Base)
variable {S : Type} {w t u z : World S} {r : Realm} {sym : SymbolId} {f : Family}
variable {xs : List Arg} {x : Arg} {n : Nat} {es : Log} {p : Program} {row : Row}
variable {i j : ObjectId} {strict : Bool} {q : Hook} {s : Text} {sign : Sign}
variable {v : V} {vs : List V} {mon : Bool} {log : Log} {k : Nat}
open TemporalTypes (Available)
open TemporalStringPrecision (Bound bound)
variable {a d : ObjectId} {ns : List Row}

def captured : Arg → Nat
  | .calendar => 0
  | _ => 1

def fn (arg : Arg) := GeneratorMeta.fn 0 "" (captured arg)

inductive Closures : World S → List Arg → List V → World S → Prop where
  | done {h : World S} : Closures h [] [] h
  | next {u t : World S} {a : Arg} {as : List Arg} {vs : List V} :
      Closures (u.push (fn a) none) as vs t →
      Closures u (a::as) (.object u.heap.nodes.length::vs) t

inductive Captured (w : World S) : List Arg → List V → Prop where
  | done : Captured w [] []
  | next {a : Arg} {i : ObjectId} {as : List Arg} {vs : List V} :
      w.heap.node i = some (fn a) → Captured w as vs → Captured w (a::as) (.object i::vs)

theorem Captured.keep (h : Captured w xs vs) (ex : w.extendsHeap t) :
    Captured t xs vs := by
  induction h with
  | done => exact .done
  | next node _ ih => exact .next (ex.2 _ _ node).1 ih

theorem closures (w : World S) (xs : List Arg) :
    ∃ vs t, Closures w xs vs t ∧ Captured t xs vs ∧ vs.length = xs.length ∧ w.extendsHeap t := by
  induction xs generalizing w with
  | nil => exact ⟨[],w,.done,.done,rfl,World.unchanged w⟩
  | cons arg tail ih =>
    obtain ⟨_,node,_,wu⟩ := World.push_state w (fn arg) none
    obtain ⟨vs,t,allocated,ready,size,ut⟩ := ih (w.push (fn arg) none)
    exact ⟨_,t,.next allocated,.next (ut.2 _ _ node).1 ready,congrArg Nat.succ size,
      World.append wu ut⟩

def desc (row : Row) := Objects.Value.primitive (.text row.description)

def wanted (row : Row) := row.expected.map fun text => Objects.Value.primitive (.text text)

def cells (row : Row) (args expected : ObjectId) : List V :=
  [desc row,.object args,.object expected]

def Visible (w : World S) (row : Row) (v : V) :=
  ∃ i a d vs, v = .object i ∧ Available w i 3 0 (cells row a d) ∧
    Captured w row.factories vs ∧ Available w a vs.length 0 vs ∧
    Available w d (wanted row).length 0 (wanted row)

theorem Visible.keep (h : Visible w row v) (ex : w.extendsHeap t) : Visible t row v := by
  obtain ⟨i,a,d,vs,id,all,nodes,args,labels⟩ := h
  exact ⟨i,a,d,vs,id,all.later ex,nodes.keep ex,args.later ex,labels.later ex⟩

def Created (r : Realm) (row : Row) (w : World S) (v : V) (t : World S) :=
  ∃ xs u a y d z i, Closures w row.factories xs u ∧ TemporalTypes.Literal r u xs a y ∧
    TemporalTypes.Literal r y (wanted row) d z ∧ TemporalTypes.Literal r z (cells row a d) i t ∧
    v = .object i

end JsProof.Test262.TemporalConstructorInfinity
