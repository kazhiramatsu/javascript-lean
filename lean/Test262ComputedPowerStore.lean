import Test262ComputedPowerSyntax

/-!
Ordinary objects restricted to the newly defined name. Identity 0 denotes the object or instance, 1 the class prototype, 2 the constructor. The remaining IDs are opaque constant closures in the Calls table.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ComputedPower
open Values (Number Datum Text)
open Objects (Key Object Descriptor Found Heap Outcome)
open Classes.DecimalKeys (Fixed splitBind)

abbrev Val := Objects.Value
abbrev Store := Heap Unit

def number (n : Number) := Objects.Value.primitive (.number n)

def receiver (isStatic : Bool) : Nat := if isStatic then 2 else 0

def code (isStatic setter : Bool) : Nat :=
  if isStatic then (if setter then 6 else 5) else (if setter then 4 else 3)

def Member.inherited : Member → Bool
  | .method .. | .pair .. => true
  | _ => false

def Member.owner (m : Member) (isStatic : Bool) : Nat :=
  if isStatic then 2 else if m.inherited then 1 else 0

def Member.description (isStatic : Bool) : Member → Descriptor
  | .field n => .fresh (number n)
  | .arrow _ => .fresh (.object (code isStatic false))
  | .method _ => .data (.object (code isStatic false)) true false true
  | .pair .. => .accessor (some (code isStatic false)) (some (code isStatic true)) false true

def Member.install (m : Member) (isStatic : Bool) (base : Object) (k : Key) : Object :=
  match m with
  | .pair .. =>
    let first := base.put k (.accessor (some (code isStatic false)) none false true)
    match first.own k with
    | some (.accessor read _ en conf) =>
      first.put k (.accessor read (some (code isStatic true)) en conf)
    | _ => first
  | _ => base.put k (m.description isStatic)

theorem Member.installed (m : Member) (st : Bool) (o : Object) (k : Key) :
    (m.install st o k).own k = some (m.description st) := by
  cases m with
  | pair a b =>
    simp only [install,Object.own_put]
    rfl
  | _ => exact Object.own_put ..

def initialized (p : Layout) (k : Key) : Store :=
  let proto : Object := {}
  let obj : Object := {prototype := if p.staticMember.isSome then some 1 else none}
  let m := p.instanceMember
  let base := if m.inherited then m.install false proto k else proto
  let instanceObj := if m.inherited then obj else m.install false obj k
  let cls : Object := match p.staticMember with
    | none => {}
    | some s => s.install true {} k
  {nodes := [instanceObj,base,cls],extra := ()}

/-- A nonempty accessor pair or method lives on the prototype in exactly
the instance cases. The receiver keeps its identity through lookup. -/
theorem lookup {p : Layout} {st m} (key : Key)
    (present : p.member st = some m)
    (well : p.staticMember = none → p.instanceMember.inherited = false) :
    Objects.search (initialized p key) (receiver st) key 2 =
      some (some ⟨m.owner st,m.description st⟩) := by
  obtain ⟨i,s⟩ := p
  cases st with
  | true =>
    change s = some m at present
    subst s
    have dest : (initialized ⟨i,some m⟩ key).node (receiver true) = some (m.install true {} key) := rfl
    rw [Objects.search,dest]
    simp only [Member.installed]
    rfl
  | false =>
    change some i = some m at present
    have eq := Option.some.inj present
    subst m
    rw [show receiver false = 0 from rfl]
    cases inh : i.inherited with
    | false =>
      let obj : Object := {prototype := if s.isSome then some 1 else none}
      have hit : (initialized ⟨i,s⟩ key).node 0 = some (i.install false obj key) := by
        dsimp only [initialized]
        rw [inh]
        rfl
      rw [Objects.search,hit]
      simp only [Member.installed,Member.owner,inh]
      rfl
    | true =>
      cases s with
      | none => have no : i.inherited = false := well rfl; rw [no] at inh; cases inh
      | some cls =>
        let h := initialized ⟨i,some cls⟩ key
        have first : h.node 0 = some {prototype := some 1} := by
          dsimp only [h,initialized]
          rw [inh]; rfl
        have parent : h.node 1 = some (i.install false {} key) := by
          dsimp only [h,initialized]
          rw [inh]; rfl
        rw [Objects.search,first]
        change Objects.search h 1 key 1 = _
        rw [Objects.search,parent]
        simp only [Member.installed,Member.owner,inh]
        rfl

end JsProof.Test262.ComputedPower
