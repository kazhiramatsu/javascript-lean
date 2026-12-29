import Test262ProxyQueryRun

/-!
A compareArray observation is expanded into one pair of length
reads and one pair of indexed reads per element. The receiver seen
by a proxy or an inherited accessor is the actual child or the
direct proxy, independently of the path to the target.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyQuery
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden fn)
open Objects.Proxies
open Assign (indexKey lengthKey)
open ProxyForward (Entry initial objectProto functionProto arrayProto callId targetId handlerId
  innerId outerOwner outerId contextId otherId resultId plain links inert invokes
  readThrough getThrough)
open ProxyForward (trapId)
open Proxies.Forward (Queries)

def original (s : Section) : View := ⟨s.ops,realm s,targetId,.object targetId⟩

def expected (s : Section) (k : Key) (v : V) : Bool :=
  read (original s) k (.actual v) && read (view s .direct) k (.actual v)

def pair (s : Section) (k : Key) (v : V) : Prop :=
  Reads (original s) k (.actual v) ∧ Reads (view s .direct) k (.actual v)

theorem compared {s k v} (ok : expected s k v = true) : pair s k v := by
  rw [expected,Bool.and_eq_true] at ok
  exact ⟨reads ok.1,reads ok.2⟩

def items (s : Section) (i : Nat) : List Nat → Bool
  | [] => true
  | n::xs => expected s (indexKey i) (num n) && items s (i+1) xs

def Items (s : Section) (i : Nat) : List Nat → Prop
  | [] => True
  | n::xs => pair s (indexKey i) (num n) ∧ Items s (i+1) xs

theorem items_sound {s i ns} (ok : items s i ns = true) : Items s i ns := by
  induction ns generalizing i with
  | nil => exact True.intro
  | cons n xs ih =>
    rw [items,Bool.and_eq_true] at ok
    exact ⟨compared ok.1,ih ok.2⟩

def check (s : Section) : Query → Bool
  | .read origin k v => read (view s origin) k v
  | .has origin k v => has (view s origin) k v
  | .array => match s.target with
    | .array ns => expected s lengthKey (num ns.length) && items s 0 ns
    | _ => false

def Observed (s : Section) : Query → Prop
  | .read origin k v => Reads (view s origin) k v
  | .has origin k v => Has (view s origin) k v
  | .array => ∃ ns, s.target = .array ns ∧
    pair s lengthKey (num ns.length) ∧ Items s 0 ns

theorem observed {s q} (ok : check s q = true) : Observed s q := by
  cases q with
  | read => exact reads ok
  | has => exact present ok
  | array =>
    rw [check] at ok
    split at ok
    next ns actual =>
      rw [Bool.and_eq_true] at ok
      exact ⟨ns,actual,compared ok.1,items_sound ok.2⟩
    · contradiction

def Program.arrays (p : Program) : Bool :=
  p.any (fun s => s.queries.any (fun q => match q with | .array => true | _ => false))

def verify (arrays : Bool) (p : Program) :=
  decide (Program.arrays p = arrays) && p.all (fun s => s.queries.all (check s))

def Passed (arrays : Bool) (p : Program) :=
  Program.arrays p = arrays ∧ ∀ s ∈ p, ∀ q ∈ s.queries, Observed s q

theorem verified {arrays p} (ok : verify arrays p = true) : Passed arrays p := by
  rw [verify,Bool.and_eq_true,Values.checked_all] at ok
  refine ⟨of_decide_eq_true ok.1,?_⟩
  intro s used q hit
  have each := ok.2 _ used
  rw [Values.checked_all] at each
  exact observed (each _ hit)

end JsProof.Test262.ProxyQuery
