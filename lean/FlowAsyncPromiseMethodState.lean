import Test262PromiseMethodExec
import FlowComponent

/-! A synchronous fragment over the PromiseMethod store. This fragment
    makes no scheduler requests itself. Lifting it to a reactive client
    preserves the client's private state. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseMethodComposition
open Async (Outcome)
open PromiseMethod (World Pair Link Job)
open Flow (Runs)


abbrev Small := Flow.Plan World Empty Empty
abbrev smallVM := Flow.plain (W := World) (Q := Empty) (R := Empty) Empty.elim

variable {A B : Type} {s t : World} {op : Small Unit} {x : Small A}
  {o : Option World} {r : Option (A × World)}

def Changes (op : Small Unit) (s : World) (o : Option World) : Prop :=
  ∀ {t}, Runs smallVM op s () t ↔ o = some t

def Gives (x : Small A) (s : World) (r : Option (A × World)) : Prop :=
  ∀ {a t}, Runs smallVM x s a t ↔ r = some (a,t)

def update (f : World → Option World) : Small Unit :=
  .read fun s => match f s with
    | none => .blocked "invalid promise operation"
    | some t => .write t (.done ())

def change (f : World → World) : Small Unit :=
  .read fun s => .write (f s) (.done ())

theorem Changes.fail {why : String} : Changes (.blocked why) s none := by
  intro t
  constructor <;> intro bad <;> cases bad

theorem Changes.done : Changes (.done ()) s (some s) := by
  intro t
  rw [Runs.done_iff,and_iff_right rfl,Option.some.injEq]

theorem Changes.read {k : World → Small Unit} (h : Changes (k s) s o) :
    Changes (.read k) s o := fun {_} => Runs.read_iff.trans h

theorem Changes.write (h : Changes op t o) : Changes (.write t op) s o :=
  fun {_} => Runs.write_iff.trans h

theorem Changes.update (f : World → Option World) : Changes (update f) s (f s) := by
  apply read
  cases f s with
  | none => exact fail
  | some => exact write done

theorem Changes.change (f : World → World) : Changes (change f) s (some (f s)) :=
  read (write done)

theorem Gives.fail {why : String} : Gives (A := A) (.blocked why) s none := by
  intro a t
  constructor <;> intro bad <;> cases bad

theorem Gives.done {a : A} : Gives (.done a) s (some (a,s)) := by
  intro v t
  rw [Runs.done_iff,Option.some.injEq,Prod.mk.injEq]

theorem Gives.read {k : World → Small A} (h : Gives (k s) s r) :
    Gives (.read k) s r := fun {_ _} => Runs.read_iff.trans h

theorem Gives.write (h : Gives x t r) : Gives (.write t x) s r :=
  fun {_ _} => Runs.write_iff.trans h

theorem Gives.action (op : World → Option (A × World)) (why : String) :
    Gives (.action op why) s (op s) := fun {_ _} => Runs.action_iff

theorem Changes.thenDo {y : Small Unit} {f : World → Option World}
    (one : Changes op s o) (two : ∀ w, Changes y w (f w)) :
    Changes (op.bind fun _ => y) s (o >>= f) := by
  intro t
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨_,u,run,rest⟩
    rw [one.mp run]
    exact (two u).mp rest
  · cases eq : o with
    | none => intro bad; cases bad
    | some u => exact fun h => ⟨(),_,one.mpr eq,(two u).mpr h⟩

theorem Changes.yielding {f : World → Option (A × World)}
    (one : Changes op s o) (two : ∀ w, Gives x w (f w)) :
    Gives (op.bind fun _ => x) s (o >>= f) := by
  intro a t
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨_,u,run,rest⟩
    rw [one.mp run]
    exact (two u).mp rest
  · cases eq : o with
    | none => intro bad; cases bad
    | some u => exact fun h => ⟨(),_,one.mpr eq,(two u).mpr h⟩

theorem Gives.thenDo {y : A → Small Unit} {f : A × World → Option World}
    (one : Gives x s r) (two : ∀ v w, Changes (y v) w (f (v,w))) :
    Changes (x.bind y) s (r >>= f) := by
  intro t
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨v,u,run,rest⟩
    rw [one.mp run]
    exact (two v u).mp rest
  · cases eq : r with
    | none => intro bad; cases bad
    | some pair =>
      obtain ⟨v,u⟩ := pair
      exact fun h => ⟨_,_,one.mpr eq,(two v u).mpr h⟩

theorem Gives.bind {y : A → Small B} {f : A × World → Option (B × World)}
    (one : Gives x s r) (two : ∀ v w, Gives (y v) w (f (v,w))) :
    Gives (x.bind y) s (r >>= f) := by
  intro b t
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨v,u,run,rest⟩
    rw [one.mp run]
    exact (two v u).mp rest
  · cases eq : r with
    | none => intro bad; cases bad
    | some pair =>
      obtain ⟨v,u⟩ := pair
      exact fun h => ⟨_,_,one.mpr eq,(two v u).mpr h⟩

end JsProof.Test262.PromiseMethodComposition
