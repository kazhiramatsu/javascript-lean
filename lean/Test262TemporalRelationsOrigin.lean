import Test262TemporalRelationsData

/-!
Only ISO-calendar values enter the ordering rules. Named UTC and
numeric offsets are represented separately even when the offsets agree.
For plain constructors, reuse the exact Number argument derivations.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelations
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii guarded unpack)
open TemporalInvalid (Realm Site Live Ready)
open ISO.Bounds (Stamp zoneNS)
open ZoneString (Zone)
open Relations (fields order zone same)
open TemporalStringSeries (Memory Ext)
open TopLevel (Goal Cell Env)
variable {S : Type} {r : Realm} {s : Signature} {f : Family} {i j k : ObjectId}
  {strict writable : Bool} {m n l u v : Memory S} {a b : Stamp} {x : String}
  {e h : Env} {ds : List Definition} {src : Source} {w t : World S} {q : Query}

structure Suitable (f : Family) (a : Stamp) : Prop where
  brand : a.payload.family = f
  valid : a.payload.valid = true

inductive Decoded (f : Family) (value : Text) : Stamp → Prop
  | read {d : ISO.Reading} : f ≠ .zonedDateTime → ISO.Parsed f value d →
      Decoded f value ⟨d.payload,none,none⟩

theorem decoded {value : Text} (ok : readString f value = some a) :
    Decoded f value a ∧ Suitable f a := by
  rw [readString] at ok
  obtain ⟨_,test,tail⟩ := unpack ok
  obtain ⟨d,hit,last⟩ := unpack tail
  cases last
  have plain : f ≠ .zonedDateTime := by
    rintro rfl
    cases test
  have fact := ISO.parsed hit
  exact ⟨.read plain fact,fact.brand,fact.valid⟩

inductive Built : Family → List Literal → Stamp → Prop
  | plain {f : Family} {xs : List Literal} {p : Payload} :
      f ≠ .zonedDateTime → (Input.mk f xs).Valid p → Built f xs ⟨p,none,none⟩
  | fixed {ns : Int} {value : Text} {tail : List Literal} {z : Zone} :
      TemporalConstruct.iso tail.head? = true → validInstant ns = true →
      ISO.Bounds.zoneKey value = some z →
      Built .zonedDateTime (.big ns :: .text value :: tail) ⟨.zonedUTC ns,z,none⟩

theorem fixed {xs : List Literal} (ok : zoned xs = some a) :
    Built .zonedDateTime xs a ∧ Suitable .zonedDateTime a := by
  cases xs with
  | nil => cases ok
  | cons n rest =>
    cases n <;> try cases ok
    case big ns =>
      cases rest with
      | nil => cases ok
      | cons v tail =>
        cases v <;> try cases ok
        case text value =>
          rw [zoned] at ok
          obtain ⟨_,test,next⟩ := unpack ok
          obtain ⟨z,hit,done⟩ := unpack next
          cases done
          have valid : TemporalConstruct.iso tail.head? = true ∧ validInstant ns = true := by
            by_cases p : TemporalConstruct.iso tail.head? = true ∧ validInstant ns = true
            · exact p
            rw [guard,ite_eq_right p] at test
            cases test
          exact ⟨.fixed valid.1 valid.2 hit,rfl,valid.2⟩

inductive Origin (f : Family) : Source → Stamp → Prop
  | ctor {xs : List Literal} {a : Stamp} : Built f xs a → Origin f (.ctor xs) a
  | fromText {value : Text} {a : Stamp} : Decoded f value a → Origin f (.fromText value) a

theorem origin (ok : src.read f = some a) : Origin f src a ∧ Suitable f a := by
  cases src with
  | fromText raw =>
    obtain ⟨read,good⟩ := decoded (value := raw) ok
    exact ⟨.fromText read,good⟩
  | ctor xs =>
    rw [Source.read] at ok
    by_cases z : f = .zonedDateTime
    · rw [ite_eq_left z] at ok
      subst f
      obtain ⟨built,good⟩ := fixed ok
      exact ⟨.ctor built,good⟩
    rw [ite_eq_right z] at ok
    cases hit : (Input.mk f xs).evaluate <;> rw [hit] at ok <;> cases ok
    have valid := TemporalConstruct.valid hit
    exact ⟨.ctor (.plain z valid),valid.2.2.1,valid.2.2.2⟩

end JsProof.Test262.TemporalRelations
