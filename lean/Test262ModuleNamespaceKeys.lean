import Test262ModuleNamespaceInternal

/-!
Own-property keys in UTF-16 code unit order, followed by Symbol.toStringTag.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleNamespace
open Values

open ModuleLive

-- Module export names are well formed Unicode strings. Array-index
-- spellings have no special position in namespace enumeration.
-- Input comes from String.toByteArray, hence UTF-8 is well formed.
-- Walk the encoded bytes directly to keep reduction in the kernel.
-- ASCII punctuation, including backslashes, is already decoded here.
def decode : List Char → Text
  | [] => []
  | a::as =>
    let x := a.toNat
    if x < 128 then x :: decode as else
    match as with
    | [] => [0xfffd]
    | b::bs =>
      let y := x % 32 * 64 + b.toNat % 64
      if x < 224 then y :: decode bs else
      match bs with
      | [] => [0xfffd]
      | c::cs =>
        let z := y % 1024 * 64 + c.toNat % 64
        if x < 240 then z :: decode cs else
        match cs with
        | [] => [0xfffd]
        | d::ds => Text.encode (z % 32768 * 64 + d.toNat % 64) ++ decode ds

def units (x : String) : Text := decode (bytes x)

def less : Text → Text → Bool
  | [],[] => false
  | [],_::_ => true
  | _::_,[] => false
  | x::xs,y::ys => if x = y then less xs ys else decide (x < y)

def insertName (x : String) : List String → List String
  | [] => [x]
  | y::ys =>
    if x = y then y::ys
    else if less (units x) (units y) then x::y::ys
    else y::insertName x ys

def candidates : Modules.Table → List String
  | [] => []
  | (_, .valid m) :: tail => m.exports.map Modules.Export.name ++ candidates tail
  | (_, .invalid _) :: tail => candidates tail

-- Every exported spelling originates in an explicit entry somewhere
-- in the graph. Resolve from the requested namespace, so star cycles,
-- ambiguous bindings and default exports use the same linker as reads.
def collect (db : Modules.Table) (owner : String) : List String → Option (List String)
  | [] => some []
  | x::xs => do
    let visible ← hasExport db owner x
    let rest ← collect db owner xs
    return if visible then insertName x rest else rest

def names (db : Modules.Table) (owner : String) : Option (List String) :=
  collect db owner (candidates db)

inductive Selection where
  | strings | symbols | all | enumerable
  deriving Repr, DecidableEq

-- Object.keys must inspect each descriptor. A TDZ fails the call.
def enumerable (db : Modules.Table) (s : Env) (owner : String) :
    List String → Option (Outcome (List Key))
  | [] => yes []
  | x::xs =>
    chain (own db s owner (.name x)) fun current => do
      let some d := current | none
      chain (enumerable db s owner xs) fun rest =>
        yes (if d.enumerable then .name x :: rest else rest)

def keys (db : Modules.Table) (s : Env) (owner : String) :
    Selection → Option (Outcome (List Key))
  | .strings => do yes ((← names db owner).map Key.name)
  | .symbols => yes [.tag]
  | .all => do yes ((← names db owner).map Key.name ++ [.tag])
  | .enumerable => do enumerable db s owner (← names db owner)

-- For a for-in body that throws on entry, only the first key can
-- be queried. The body is never entered if that query itself throws.
def first (db : Modules.Table) (s : Env) (owner : String) : Option (Outcome Bool) := do
  match ← names db owner with
  | [] => yes false
  | x::_ => chain (own db s owner (.name x)) fun current => do
    let some d := current | none
    yes d.enumerable

theorem inserted (x : String) (xs : List String) : x ∈ insertName x xs := by
  induction xs with
  | nil => exact .head _
  | cons y ys ih =>
    rw [insertName]
    by_cases e : x = y
    · rw [ite_eq_left e,e]
      exact .head _
    · rw [ite_eq_right e]
      by_cases lt : less (units x) (units y) = true
      · rw [ite_eq_left lt]
        exact .head _
      · rw [ite_eq_right lt]
        exact .tail _ ih

theorem insert_mem (x key : String) (xs : List String) :
    key ∈ insertName x xs ↔ key = x ∨ key ∈ xs := by
  induction xs with
  | nil => simp [insertName]
  | cons y ys ih =>
    rw [insertName]
    by_cases e : x = y
    · rw [ite_eq_left e,e]
      simp
    · rw [ite_eq_right e]
      by_cases lt : less (units x) (units y) = true
      · rw [ite_eq_left lt,List.mem_cons]
      · rw [ite_eq_right lt,List.mem_cons,ih,List.mem_cons]
        exact or_left_comm

theorem collected {db owner input output} (ok : collect db owner input = some output) (x : String) :
    x ∈ output ↔ x ∈ input ∧ hasExport db owner x = some true := by
  induction input generalizing output with
  | nil =>
    cases ok
    simp
  | cons a tail ih =>
    rw [collect] at ok
    obtain ⟨showKey,seen,more⟩ := Objects.Assign.bind_some_iff.mp ok
    obtain ⟨rest,got,result⟩ := Objects.Assign.bind_some_iff.mp more
    cases result
    cases showKey with
    | false =>
      change x ∈ rest ↔ _
      rw [ih got,List.mem_cons]
      constructor
      · exact fun p => ⟨.inr p.1,p.2⟩
      · rintro ⟨eq|inside,h⟩
        · cases eq
          rw [seen] at h
          cases h
        · exact ⟨inside,h⟩
    | true =>
      change x ∈ insertName a rest ↔ _
      rw [insert_mem,ih got,List.mem_cons]
      constructor
      · rintro (eq|p)
        · cases eq
          exact ⟨.inl rfl,seen⟩
        · exact ⟨.inr p.1,p.2⟩
      · rintro ⟨eq|inside,h⟩
        · exact .inl eq
        · exact .inr ⟨inside,h⟩

theorem own_keys {db owner xs} (h : names db owner = some xs) (s : Env) :
    keys db s owner .strings = yes (xs.map Key.name) ∧
    keys db s owner .all = yes (xs.map Key.name ++ [.tag]) := by
  rw [keys,keys,h]
  exact ⟨rfl,rfl⟩

theorem first_tdz {db s owner x xs}
    (order : names db owner = some (x::xs))
    (tdz : own db s owner (.name x) = abrupt .reference) :
    keys db s owner .enumerable = abrupt .reference ∧ first db s owner = abrupt .reference := by
  rw [keys,first,order]
  change enumerable db s owner (x::xs) = _ ∧ (chain (own db s owner (.name x)) _) = _
  rw [enumerable,tdz]
  exact ⟨rfl,rfl⟩

end JsProof.Test262.ModuleNamespace
