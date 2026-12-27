import Test262ModuleNamespaceSyntax

/-!
Private slots and the top-level namespace operations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleNamespace
open Values

open ModuleLive

def savedAt (loc : Location) : Saved → Option Item
  | [] => none
  | (k,v)::rest => if loc = k then some v else savedAt loc rest

def fromCore : ModuleLive.Completion → Observed
  | .value v => yes (.plain v)
  | .raised e => abrupt e

def localValue (s : World) (owner x : String) : Observed := do
  let loc : Location := ⟨owner,x⟩
  if let some v := savedAt loc s.saved then yes v
  else fromCore (← ModuleLive.get s.locals loc)

def store (s : World) (owner x : String) (v : Item) : Option World := do
  let loc : Location := ⟨owner,x⟩
  let .direct true (some _) ← slot loc s.locals | none
  return {s with saved := (loc,v)::s.saved}

def flag (b : Bool) : Observed := yes (.plain (.scalar (.flag b)))
def count (n : Nat) : Observed := yes (.plain (.scalar (.number (Number.ofNat n))))

def plain (v : Option (Outcome V)) : Observed :=
  chain v fun value => yes (.plain value)

def keyValue (s : World) (owner : String) : KeyExpr → Option Key
  | .constant key => some key
  | .variable x => do
    let .ok .symbol ← localValue s owner x | none
    return .fresh

def target (db : Modules.Table) (s : World) (owner : String) (p : Path) : Option String := do
  let .ok (.plain (.space m)) ← localValue s owner p.root | none
  match p.field with
  | none => return m
  | some key =>
    let .ok (.space child) ← read db s.locals m (.name key) | none
    return child

def descriptorField (d : Descriptor) : String → Observed
  | "value" => yes (.plain d.value)
  | "enumerable" => flag d.enumerable
  | "configurable" => flag d.configurable
  | "writable" => flag d.writable
  | _ => none

def index : List Key → Nat → Option Key
  | [], _ => none
  | x::_, 0 => some x
  | _::xs, n+1 => index xs n

def indexOfTag : List Key → Option Nat
  | [] => none
  | .tag::_ => some 0
  | _::xs => (indexOfTag xs).map Nat.succ

def decimal : Nat → List Char → Option Nat
  | n,[] => some n
  | n,c::cs => do
    guard (48 ≤ c.toNat && c.toNat ≤ 57)
    decimal (n*10 + (c.toNat-48)) cs

def arrayIndex (key : String) : Option Nat := do
  let c::cs := bytes key | none
  guard (c != '0' || cs.isEmpty)
  let n ← decimal 0 (c::cs)
  guard (n < 4294967295)
  return n

def arrayField (xs : List Key) (key : String) : Observed := do
  if key == "length" then count xs.length
  else
    let n ← arrayIndex key
    let some (.name x) := index xs n | none
    yes (.plain (.scalar (.text (units x))))

def property (db : Modules.Table) (s : World) (owner x : String) (key : KeyExpr) : Observed := do
  let actual ← keyValue s owner key
  chain (localValue s owner x) fun value =>
    match value, actual with
    | .plain (.space m), k => plain (read db s.locals m k)
    | .descriptor d,.name k => descriptorField d k
    | .keys xs,.name k => arrayField xs k
    | _,_ => none

def access (db : Modules.Table) (s : World) (m : String) (key : Key) : Access → Observed
  | .has => do flag (← has db m key)
  | .own => chain (own db s.locals m key) fun d => flag d.isSome
  | .enumerable =>
    chain (own db s.locals m key) fun d => flag (d.any Descriptor.enumerable)
  | .descriptor =>
    chain (own db s.locals m key) fun d =>
      match d with
      | none => yes (.plain undef)
      | some entry => yes (.descriptor entry)
  | .delete strict => plain (remove db m key strict)
  | .set strict d => plain (set m key (.scalar d) strict)
  | .define throwing c =>
    chain (defineProperty db s.locals m key c) fun ok =>
      if throwing then
        if ok then yes (.plain (.space m)) else abrupt .typeError
      else flag ok

def proto (s : World) (owner m : String) : Proto → Observed
  | .get => yes (.plain (prototype m))
  | .instance => do
    let .scalar .null := prototype m | none
    flag false
  | .extensible => flag (extensible m)
  | .prevent reflect =>
    if reflect then flag (preventExtensions m)
    else if preventExtensions m then yes (.plain (.space m)) else abrupt .typeError
  | .change reflect other => do
    if let some x := other then
      let .ok .object ← localValue s owner x | none
    plain (setPrototype m (!reflect) other.isNone)

end JsProof.Test262.ModuleNamespace
