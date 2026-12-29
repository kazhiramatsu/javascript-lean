import Test262TypedRABPrototypeRealm
import Test262TypedRABRestoredProof

/-!
In the controlled optional realm a live numeric index masks the
prototype data. After shrinking the view, both the typed [[HasProperty]]
answer and the typed [[Get]] result differ from ordinary search even
though that lookup still finds a valid property.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABPrototype
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedRABRestored (new_view opening visible unavailable read written Observed snap fresh)
open Resizable (Block Resize resized)
open TypedArrays (Element Witness)
open DataViews (zeros)
open Assign (indexKey)
open Prototypes (legacyKey legacySetter)

def initial (p : Program) : Block := ⟨p.start,p.max,zeros⟩
def number (n : Nat) : V := .primitive (.number (.ofNat n))

def Seen (p : Program) (le : Bool) (b : Block) (live : Bool) (v : V) :=
  let a := snap .int8 le p.count b
  TypedArrayIndex.has a (changed p) (indexKey p.index) 2 = some live ∧
    TypedArrayIndex.fetch call a (changed p) (indexKey p.index) (.object 1) 2 =
      some (.normal v,changed p)

structure Actions (p : Program) (le : Bool) (b t : Block) : Prop where
  constructed : TypedArrays.Region.Constructed (opening .int8 p.count p.start) 1 ()
    (.ok (snap .int8 le p.count (initial p)).record,())
  setter : Installed p
  assigned : TypedRABRestored.Set .int8 le p.count p.index p.value (initial p) b
  loaded : Seen p le b true (number p.expected)
  shrunk : Resize 0 b p.next true (true,t)
  after : Seen p le t false .undef
  contrast : Objects.get call (changed p) 1 (indexKey p.index) (.object 1) 2 =
    some (.normal (.primitive (.text p.inherited)),changed p)

def Passed (p : Program) : Prop := ∀ le, ∃ b t, Actions p le b t

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  obtain ⟨max,_,small,valid,room,cut,digit,same⟩ := of_decide_eq_true ok
  intro le
  have size : p.count * Element.int8.bytes ≤ (initial p).size := by
    change p.count * 1 ≤ p.start
    rw [Nat.mul_one]
    exact room
  obtain ⟨b,write,load,_⟩ := written size small valid (Nat.lt_succ_of_le digit) le
  have capacity : p.next ≤ b.maximum := by
    rw [write.2.1]
    exact Nat.le_trans (Nat.le_of_lt cut) (Nat.le_trans room max)
  have resize := Resize.transferred (id:=0) capacity
  refine ⟨b,_,new_view le size,installed p,write,?_,resize,?_,?_⟩
  · have fits : p.count * Element.int8.bytes ≤ b.size := by rw [write.1];exact size
    have got := read (le:=le) fits small valid (changed p) 2
    rw [load] at got
    rw [same]
    exact ⟨got.1,got.2 call (.object 1)⟩
  · have short : (resized 0 b p.next).size < p.count * Element.int8.bytes := by
      change p.next < p.count * 1
      rw [Nat.mul_one]
      exact cut
    have miss := unavailable (le:=le) short small (changed p) 2
    exact ⟨miss.1,miss.2 call (.object 1)⟩
  · exact Objects.get_iff.mp ⟨_,(installed p).inherited,.data⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedRABPrototype
