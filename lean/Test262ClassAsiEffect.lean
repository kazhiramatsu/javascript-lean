import Test262ClassAsiRead

/-!
Field bodies are always strict. Bracket assignment uses PutValue
and yields its RHS. Bracket access on a string boxes the base and
reads one UTF-16 code unit. The in operator uses HasProperty only.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassAsi
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Objects.ClassDefinition (Parent Heritage Defined method)
open JsProof.Test262.Runtime (Lexeme)
open Objects.ClassDefinition (Field Pending Captured Filled capture fill stage)
open ClassStatic (blank)
open CompoundAccess (constant)

def write (id : ObjectId) (k : Text) (v : V) :=
  Objects.Assignment.Property.actions plain true (constant (.object id))
    (constant (.primitive (.text k))) (constant v)

def member (h : World) (x : String) : Option (Outcome State V) := do
  let left ← ObjectBox.lookup h x
  let right ← ClassDefault.objectId h "z"
  let (.normal k,t) ← Objects.Compound.Property.key plain h left | none
  let found ← search t right k t.nodes.length
  return (.normal (flag found.isSome),t)

def indexed (h : World) (s : Text) (n : Nat) : Option (Outcome State V) := do
  let (.normal (_,v),t) ← Objects.Compound.Property.read plain h
    (.primitive (.text s),num n) | none
  return (.normal v,t)

def eval (h : World) : Expression → Option (Outcome State V)
  | .value v => some (.normal v,h)
  | .slot x => do return (.normal (← ObjectBox.lookup h x),h)
  | .write k v => do
    let id ← ClassDefault.objectId h "obj"
    Objects.Assignment.run (write id k v) h
  | .indexed s n => indexed h s n
  | .member x => member h x

def init (h : World) (_ : ObjectId) (expr : Expression) := eval h expr

def Has (h : World) (x : String) (v : V) (t : World) :=
  ∃ left right k hit, ObjectBox.lookup h x = some left ∧
    ClassDefault.objectId h "z" = some right ∧
    Objects.Compound.Property.key plain h left = some (.normal k,t) ∧
    Search t right k t.nodes.length hit ∧ v = flag hit.isSome

variable {h t : World} {k : Text} {n : Nat} {x : String} {v a : V}

theorem member_iff : eval h (.member x) = some (.normal v,t) ↔ Has h x v t := by
  constructor
  · intro ok
    obtain ⟨_,first,ok⟩ := unpack ok
    obtain ⟨_,second,ok⟩ := unpack ok
    obtain ⟨⟨tag,_⟩,key,ok⟩ := unpack ok
    cases tag <;> try cases ok
    obtain ⟨_,hit,done⟩ := unpack ok
    cases done
    exact ⟨_,_,_,_,first,second,key,search_iff.mpr hit,rfl⟩
  · rintro ⟨_,_,_,_,first,second,key,hit,rfl⟩
    exact repack first (repack second (repack key (repack (search_iff.mp hit) rfl)))

theorem write_iff : eval h (.write k a) = some (.normal v,t) ↔
    ∃ id, ClassDefault.objectId h "obj" = some id ∧
      Objects.Assignment.Executes (write id k a) h (.normal v,t) := by
  constructor
  · intro ok
    obtain ⟨_,id,done⟩ := unpack ok
    exact ⟨_,id,Objects.Assignment.run_iff.mp done⟩
  · rintro ⟨_,id,done⟩
    exact repack id (Objects.Assignment.run_iff.mpr done)

theorem write_effect (ok : eval h (.write k a) = some (.normal v,t)) :
    v = a ∧ ∃ id, ClassDefault.objectId h "obj" = some id ∧
      Objects.Set plain.calls h id (.string k) a (.object id) h.nodes.length (.normal true,t) := by
  obtain ⟨id,target,ran⟩ := write_iff.mp ok
  obtain ⟨_,_,_,_,_,first,second,rhs,written⟩ := Objects.Assignment.Property.success.mp ran
  cases first
  cases second
  cases rhs
  cases written with
  | normal box rest =>
    cases box
    cases rest with
    | normal name set =>
      cases name
      obtain ⟨⟨out,_⟩,applied,result⟩ := set
      cases out with
      | normal b =>
        cases b <;> cases result
        exact ⟨rfl,_,target,applied⟩
      | _ => cases result
    | _ => contradiction
  | _ => contradiction

theorem indexed_get (ok : eval h (.indexed k n) = some (.normal v,t)) :
    ∃ obj u prop w,
      Lineage.coerce plain.realm h (.primitive (.text k)) = some (.normal obj,u) ∧
      Objects.Compound.Property.key plain u (num n) = some (.normal prop,w) ∧
      Get plain.calls w obj prop (.primitive (.text k)) w.nodes.length (.normal v,t) := by
  obtain ⟨⟨out,_⟩,read,done⟩ := unpack ok
  cases out with
  | normal pair =>
    cases pair
    cases done
    obtain ⟨_,_,_,_,coerced,name,_,got⟩ := Objects.Compound.Property.getter read
    exact ⟨_,_,_,_,coerced,name,got⟩
  | _ => cases done
end JsProof.Test262.ClassAsi
