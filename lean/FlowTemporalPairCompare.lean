import FlowTemporalPairLabel

/-!
The plain and ISO duration reads come from the two independently
initialized bindings. Verify both payloads against the same expected
delta and check the helper fields in order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPairComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key ascii)
open TemporalMerge (Params Calendars At)
open TemporalMove (Context Store)
open TemporalDistance (Host Call)
open TopLevel (Env)
open TemporalDense
open Values (Text)
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j : ObjectId} {v z : DateValue} {d : Shift.Amount} {r : Host} {strict opt : Bool} {c : Context}
  {e f g : Env} {msg : Text} {target : Object}
open TemporalMatrix (Entry)
open TemporalPair (Sample Row Slot)
variable {x y : Sample} {q : Row} {s : Slot} {p : TemporalPair.Program}
  {outer : Env} {tag : Option Civil.System} {week first ym : Bool}
  {n k id : ObjectId} {vs : List V} {ks : List Key}

open TemporalPair (delta results message Equal Twice)

def equal (strict : Bool) (r : Host) (c : Context) (s : Slot) (g : Env)
    (week : Bool) (n k : ObjectId) (msg : Text) : Plan S :=
  let d := delta c week s.first s.second
  see strict g (key (results week)) (.object n) <|
  see strict g (key (results week ++ "ISO")) (.object k) <|
  label r c s.left s.first <|
  label r c s.right s.second <|
  before (fun _ _ => msg = message s.first s.second week) <|
  before (fun w _ => seen r d n w) <|
  before (fun w _ => seen r d k w) <|
    TemporalDense.compare skip d (TemporalPair.arguments d)

theorem equal_iff :
    Pass (equal strict r c s g week n k msg) w a t b ↔
      Equal strict r c s g w a week n k msg ∧ t = w ∧ b = a := by
  unfold equal Equal
  dsimp only
  rw [see_iff,see_iff,label_iff,label_iff,before_iff,before_iff,seen_iff,before_iff,seen_iff,
    compare_iff,skip_iff]
  constructor
  · rintro ⟨one,two,left,right,eq,src,dst,state,check⟩
    exact ⟨⟨one,two,left,right,eq,src,dst,check⟩,state⟩
  · rintro ⟨⟨one,two,left,right,eq,src,dst,check⟩,state⟩
    exact ⟨one,two,left,right,eq,src,dst,state,check⟩

def twice (strict : Bool) (r : Host) (c : Context) (s : Slot) (outer : Env)
    (i j : ObjectId) (week : Bool) (e g : Env) : Plan S :=
  choose fun n => choose fun f =>
  seq (returned strict r c s.first s.second (some c.p.system)
      s.left s.right week n outer (key "one") (key "two")) <|
  before (fun _ _ => Initialize strict e (key (results week)) (.object n) f) <|
  choose fun k =>
  seq (returned strict r c s.first s.second none i j week k f (key "oneISO") (key "twoISO")) <|
  before (fun _ _ => Initialize strict f (key (results week ++ "ISO")) (.object k) g) <|
    equal strict r c s g week n k (message s.first s.second week)

theorem twice_iff :
    Pass (twice strict r c s outer i j week e g) w a t b ↔
      Twice strict r c s outer i j week e w a g t b := by
  rw [twice,choose_iff]
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨f,next⟩ := choose_iff.mp h
    obtain ⟨m,l,orig,rest⟩ := seq_iff.mp next
    obtain ⟨one,two,original⟩ := returned_iff.mp orig
    rw [before_iff,initialize_iff,choose_iff] at rest
    obtain ⟨init,k,tail⟩ := rest
    obtain ⟨u,d,iso,last⟩ := seq_iff.mp tail
    obtain ⟨left,right,copy⟩ := returned_iff.mp iso
    obtain ⟨assign,checked⟩ := before_iff.mp last
    obtain ⟨eq,rfl,rfl⟩ := equal_iff.mp checked
    exact ⟨n,k,f,m,l,_,one,two,original,init,left,right,copy,initialize_iff.mp assign,eq⟩
  · rintro ⟨n,k,f,m,l,msg,one,two,original,init,left,right,copy,assign,eq⟩
    have exactMsg : msg = message s.first s.second week := eq.2.2.2.2.1
    subst msg
    exact ⟨n,choose_iff.mpr ⟨f,seq_iff.mpr ⟨m,l,returned_iff.mpr ⟨one,two,original⟩,
      before_iff.mpr ⟨initialize_iff.mpr init,choose_iff.mpr ⟨k,
        seq_iff.mpr ⟨t,b,returned_iff.mpr ⟨left,right,copy⟩,before_iff.mpr
          ⟨initialize_iff.mpr assign,equal_iff.mpr ⟨eq,rfl,rfl⟩⟩⟩⟩⟩⟩⟩⟩

end JsProof.Test262.TemporalPairComposition
