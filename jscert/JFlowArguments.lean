import JFlowIntegers

/-!
BigInt scopes are closed at the declaration. The contract accepts
all integer assignments with arbitrary extra arguments, a receiver and
an incoming heap. Name lookup is proved directly on the call frame.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.Arguments
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula

open Certificate Integers
variable {x : String} {keys : List String} {input : InputsByName} {extra : List Val}
  {m : Module} {fn : Flow.Decl} {t : ReadFormula.Term} {n : Nat}

def pack (keys : List String) (input : InputsByName) : List Val :=
  keys.map fun key => big (input key)

theorem find (member : x ∈ keys) :
    (Env.params keys (pack keys input ++ extra)).find? (fun c => c.name == x) =
      some ⟨x,.direct (big (input x)),true⟩ := by
  induction keys with
  | nil => cases member
  | cons key rest ih =>
    change (Cell.mk key (.direct (big (input key))) true ::
      Env.params rest (pack rest input ++ extra)).find? _ = _
    rw [List.find?_cons]
    by_cases same : key = x
    · cases same
      have cmp : (x == x) = true := @decide_eq_true _ (String.decEq x x) rfl
      dsimp only
      rw [cmp]
    · have cmp : (key == x) = false := @decide_eq_false _ (String.decEq key x) same
      dsimp only
      rw [cmp]
      exact ih ((List.mem_cons.mp member).resolve_left (Ne.symm same))

theorem lookup (heap : Heap) (receiver : Val) (present : x ∈ fn.params) :
    Module.lookup m (entry fn heap receiver (pack fn.params input ++ extra)) x =
      some (big (input x)) := by
  rw [Module.lookup,Module.reference]
  dsimp only [entry]
  rw [Env.find,find present]
  rfl

def inScope (fn : Flow.Decl) (t : ReadFormula.Term) : Bool :=
  (names t).all fun key => fn.params.any fun name => name == key

theorem every {A : Type} {a : A} {xs : List A} {p : A → Bool} (all : xs.all p = true)
    (member : a ∈ xs) : p a = true := by
  induction xs with
  | nil => cases member
  | cons b bs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp all
    rcases List.mem_cons.mp member with rfl | rest
    · exact head
    · exact ih tail rest

theorem present {xs : List String} (hit : xs.any (fun a => a == x) = true) :
    x ∈ xs := by
  induction xs with
  | nil => cases hit
  | cons a rest ih =>
    by_cases same : a = x
    · cases same
      exact .head rest
    · change ((a == x) || rest.any (fun b => b == x)) = true at hit
      have cmp : (a == x) = false := @decide_eq_false _ (String.decEq a x) same
      rw [cmp] at hit
      exact .tail _ (ih hit)

theorem local_name (closed : inScope fn t = true) (used : x ∈ names t) :
    x ∈ fn.params :=
  present (every (p := fun key => fn.params.any fun name => name == key) closed used)

def admitted (fn : Flow.Decl) (t : ReadFormula.Term) :=
  decide fn.params.Nodup && inScope fn t && allowed t

theorem certify (checked : admitted fn t = true) (heap : Heap) (r : Val)
    (input : InputsByName) (extra : List Val) :
    let s := entry fn heap r (pack fn.params input ++ extra)
    Ready m s t ∧ observed m s t = some (Exponent.result (value input t)) := by
  obtain ⟨both,legal⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨_,closed⟩ := Bool.and_eq_true_iff.mp both
  let s := entry fn heap r (pack fn.params input ++ extra)
  have read (key) (used : key ∈ names t) : Module.lookup m s key = some (big (input key)) :=
    lookup heap r (local_name closed used)
  have all : Reads (locals m s (names t)) input t := fun key used => stored used (read key used)
  refine ⟨fun key used => ⟨_,.int _,read _ used⟩,?_⟩
  change observed m s t = _
  dsimp only [observed]
  rw [equality legal all]
  rfl


theorem pack_eq {f g : InputsByName} (agree : ∀ key ∈ keys, f key = g key) :
    pack keys f = pack keys g := by
  induction keys with
  | nil => rfl
  | cons a rest ih =>
    have first := agree a (.head rest)
    have later := ih fun _ mem => agree _ (.tail a mem)
    change big (f a) :: pack rest f = big (g a) :: pack rest g
    rw [first,later]

theorem assignment {xs : List Int} (distinct : keys.Nodup) (arity : xs.length = keys.length) :
    ∃ f, pack keys f = xs.map big := by
  induction keys generalizing xs with
  | nil =>
    cases xs with
    | nil => exact ⟨fun _ => 0,rfl⟩
    | cons => cases arity
  | cons a rest ih =>
    cases xs with
    | nil => cases arity
    | cons x tail =>
      obtain ⟨fresh,ok⟩ := List.nodup_cons.mp distinct
      obtain ⟨f,eq⟩ := ih ok (Nat.succ.inj arity)
      let g := fun key : String => if key == a then x else f key
      have atHead : g a = x := by
        have cmp : (a == a) = true := @decide_eq_true _ (String.decEq a a) rfl
        dsimp only [g]
        rw [cmp,ite_eq_left rfl]
      have restEq : pack rest g = pack rest f := by
        apply pack_eq
        intro name mem
        have diff : name ≠ a := fun same => fresh (same ▸ mem)
        have cmp : (name == a) = false := @decide_eq_false _ (String.decEq name a) diff
        dsimp only [g]
        rw [cmp]
        rfl
      refine ⟨g,?_⟩
      change big (g a) :: pack rest g = big x :: tail.map big
      rw [atHead,restEq,eq]

def contract (fn : Flow.Decl) (t : ReadFormula.Term) : Flow.Contract where
  name := fn.name
  pre := fun _ _ args => ∃ input more, args = pack fn.params input ++ more
  post := fun heap _ args out final => final = heap ∧
    ∀ input more, args = pack fn.params input ++ more → out = Exponent.result (value input t)

theorem all_arguments {xs : List Int} (ok : admitted fn t = true)
    (arity : xs.length = fn.params.length) (heap : Heap) (r : Val) (more : List Val) :
    (contract fn t).pre heap r (xs.map big ++ more) := by
  obtain ⟨both,_⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨unique,_⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨f,eq⟩ := assignment (of_decide_eq_true unique) arity
  exact ⟨f,more,by rw [eq]⟩

theorem valid (heap : Heap) (v : Val) (used : v ∈ pack keys input) : validValue heap v := by
  induction keys with
  | nil => cases used
  | cons a rest ih =>
    change v ∈ big (input a) :: pack rest input at used
    rcases List.mem_cons.mp used with rfl | later
    · trivial
    · exact ih later

theorem proof (compiled : function n fn = some t) (checked : admitted fn t = true) :
    Proof n m fn (contract fn t) := by
  refine ⟨rfl,?_,t,compiled,?_⟩
  · let allZero : InputsByName := fun _ => 0
    refine Contract.witness (args := pack fn.params allZero) (valid _) ?_
    exact ⟨allZero,[],(List.append_nil _).symm⟩
  · rintro heap r _ ⟨input,more,rfl⟩
    obtain ⟨ready,answer⟩ := certify (m := m) checked heap r input more
    refine ⟨ready,_,answer,rfl,?_⟩
    intro other rest same
    have answer' := (certify (m := m) checked heap r other rest).2
    rw [← same] at answer'
    exact Option.some.inj (answer.symm.trans answer')

end JsProof.JSCert.FlowBridge.Arguments
