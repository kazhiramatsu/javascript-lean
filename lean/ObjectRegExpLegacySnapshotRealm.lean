import ObjectRegExpLegacyAccessGet

/-! Ordinary reads in either a standard-only realm or a realm with
the optional legacy RegExp constructor accessors. When those accessors
are enabled, every slot may hold an arbitrary valid post-match string.
No assumption about the actual capture text enters the comparison. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
namespace JsProof.Objects.RegExpLegacySnapshot
open Values (Text)
open RegExpLegacyAccess (Slot Name World Convert constructor call ordinary_get read)

inductive Column where
  | source | left | right | matched | first | second
  deriving DecidableEq, Repr, Lean.ToExpr

def columns : List Column := [.source,.left,.right,.matched,.first,.second]

def Column.property (short : Bool) : Column → Option Name
  | .source => none
  | .left => some (.field .left short)
  | .right => some (.field .right short)
  | .matched => some (.field .lastMatch short)
  | .first => some (.capture .one)
  | .second => some (.capture .two)

def Column.label (c : Column) (short : Bool) : Text :=
  match c.property short with
  | some n => n.units
  | none => [115,111,117,114,99,101]

structure Result where
  extension : Bool
  values : Slot → Text

def Result.value (r : Result) (c : Column) : Value :=
  match c.property false with
  | none => .undef
  | some n => if r.extension then .primitive (.text (r.values n.slot)) else .undef

theorem alias_slot {c : Column} {b : Bool} {n : Name} (hit : c.property b = some n)
    (r : Result) :
    r.value c = if r.extension then .primitive (.text (r.values n.slot)) else .undef := by
  cases c <;> cases b <;> cases hit <;> rfl

def owner := 0
def functionProto := 1
def objectProto := 2
def recordId := 37

def legacy (enabled : Bool) : Object :=
  if enabled then constructor (some functionProto)
  else {prototype := some functionProto}

def globals (r : Result) : World Unit :=
  ⟨[legacy r.extension,{prototype := some objectProto},{}] ++
    List.replicate 34 {prototype := some functionProto},⟨(),fun slot => some (r.values slot)⟩⟩

def bag (r : Result) : Object :=
  {prototype := some objectProto,
   properties := columns.map (fun c => (.string (c.label true),.fresh (r.value c)))}

def saved (r : Result) := ((globals r).allocate (bag r)).2

theorem fresh (r : Result) :
    (globals r).node recordId = none ∧ (saved r).node recordId = some (bag r) :=
  ⟨rfl,rfl⟩

def access (cast : Convert Unit) (h : World Unit) (id : ObjectId) (k : Text) (v : Value) :=
  Get (call owner cast) h id (.string k) (.object id) 3 (.normal v,h)

theorem getter (cast : Convert Unit) (r : Result) (b : Bool) (c : Column) (h : World Unit)
    (here : h.node owner = some (legacy r.extension))
    (fn : h.node functionProto = some {prototype := some objectProto})
    (obj : h.node objectProto = some {})
    (fields : ∀ k, h.extra.slots k = some (r.values k)) :
    access cast h owner (c.label b) (r.value c) := by
  unfold access
  cases hit : c.property b with
  | none =>
    cases c <;> cases hit
    rw [get_iff,get,search,here]
    cases r.extension <;>
      change Option.map _ (search _ functionProto _ 2) = _ <;>
      rw [search,fn] <;> change Option.map _ (search _ objectProto _ 1) = _ <;>
      rw [search,obj] <;> rfl
  | some n =>
    rw [alias_slot hit r,Column.label,hit]
    cases present : r.extension with
    | true =>
      rw [present] at here
      change h.node owner = some (constructor (some functionProto)) at here
      have atKey : RegExpLegacyAccess.Exposes h owner owner n 3 := by
        rw [RegExpLegacyAccess.Exposes,search,here]
        dsimp only
        rw [RegExpLegacyAccess.owns]
      have readIt := ordinary_get (cast:=cast) (r:=.object owner) atKey
      rw [RegExpLegacyAccess.read,ite_eq_left rfl,fields] at readIt
      exact readIt
    | false =>
      rw [present] at here
      rw [get_iff,get,search,here]
      change Option.map _ (search _ functionProto _ 2) = _
      rw [search,fn]
      change Option.map _ (search _ objectProto _ 1) = _
      rw [search,obj]
      rfl

end JsProof.Objects.RegExpLegacySnapshot
