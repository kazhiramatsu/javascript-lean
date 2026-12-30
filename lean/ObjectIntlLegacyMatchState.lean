import ObjectRegExpLegacyAccessGet
import ObjectRegExpSearch
import ObjectIntlPrototype

/-!
RegExp legacy features revision e4257f8e83c4d4b648ef1b6150c01ba5938def37.
The pinned helper resets through an empty non-capturing match. It reads
the nineteen accessor names plus the unstandardized $* property, absent
in the pristine realm projection. No disabled-slot sentinel is used.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LegacyMatch
open RegExpLegacyAccess
open Values (Text)

def emptyHit : RegExpCore.Hit := ⟨RegExpCore.initial 0 [],RegExpCore.initial 0 []⟩

/-- UpdateLegacyRegExpStaticProperties, restricted to a successful match
of a same-realm, enabled pattern with zero captures. -/
def value (s : Text) (a : RegExpCore.Hit) : Slot → Text
  | .field .input => s
  | .field .lastMatch => a.start.substring a.stop
  | .field .lastParen => []
  | .field .left => s.take a.start.index
  | .field .right => s.drop a.stop.index
  | .capture _ => []

def reset {S} (h : World S) : World S :=
  {h with extra:={h.extra with slots:=fun k => some (value [] emptyHit k)}}

theorem cleared {S} (h : World S) (k) : (reset h).extra.slots k = some [] := by
  cases k with
  | field f => cases f <;> rfl
  | capture _ => rfl

abbrev Property := Option RegExpLegacyAccess.Name

def labels : List Property :=
  digits.map (fun d => some (.capture d)) ++ [some (.field .input true),none] ++
    fields.tail.map (fun f => some (.field f true)) ++
    fields.map (fun f => some (.field f false))

def key : Property → Key
  | some n => n.key
  | none => .string [36,42]

def answer : Property → Value
  | some _ => .primitive (.text [])
  | none => .undef

def snapshot : Object :=
  ⟨none,true,(labels.map fun p => (key p,Descriptor.fresh (answer p)))⟩

theorem twenty : labels.length = 20 := rfl
theorem listed (p : Property) : labels.any (fun t => decide (p = t)) = true := by
  cases p with
  | none => rfl
  | some n =>
    cases n with
    | capture d => cases d <;> rfl
    | field f b => cases f <;> cases b <;> rfl

theorem recorded (p : Property) :
    snapshot.own (key p) = some (.fresh (answer p)) := by
  cases p with
  | none => rfl
  | some n =>
    cases n with
    | capture d => cases d <;> rfl
    | field f b => cases f <;> cases b <;> rfl

variable {S : Type}

structure Ready (h : World S) : Prop where
  owner : h.node 0 = some (constructor none)
  record : h.node 1 = some snapshot
  reset : ∀ k, h.extra.slots k = some []

theorem prepare {h : World S} (owner : h.node 0 = some (constructor none))
    (record : h.node 1 = some snapshot) : Ready (reset h) :=
  ⟨owner,record,cleared h⟩

def Read (h : World S) (cast : Convert S) (i : ObjectId) (p : Property) :=
  Get (call 0 cast) h i (key p) (.object i) 1 (.normal (answer p),h)

theorem live {h : World S} (ok : Ready h) (cast : Convert S) (p : Property) :
    Read h cast 0 p := by
  cases p with
  | none =>
    have miss : (constructor none).own (key none) = none := rfl
    exact ⟨none,.missing ok.owner miss rfl,.absent⟩
  | some n =>
    have read := ordinary_get (cast:=cast) (r:=.object 0) (from_home ok.owner n)
    rw [RegExpLegacyAccess.read,ite_eq_left rfl,ok.reset] at read
    exact read

theorem saved {h : World S} (ok : Ready h) (cast : Convert S) (p : Property) :
    Read h cast 1 p :=
  ⟨_,.own ok.record (recorded p),.data⟩

inductive Equal (h : World S) (cast : Convert S) : List Property → Prop where
  | done : Equal h cast []
  | step : Read h cast 0 p → Read h cast 1 p → Equal h cast ps → Equal h cast (p::ps)

theorem matched {h : World S} (ok : Ready h) (cast : Convert S) (items) :
    Equal h cast items := by
  induction items with
  | nil => exact .done
  | cons p _ ih => exact .step (live ok cast p) (saved ok cast p) ih

end JsProof.Objects.Intl.LegacyMatch
