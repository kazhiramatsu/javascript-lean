import Test262SmCloseHost

/-!
Every receipt quantifies over the incoming counters, arguments and factory. No method can be called twice on an already failing path. Only the generator consumer reads the value of a nonterminal result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClose
open Objects YieldDelegate
open Values (Text)
open GeneratorMeta (flag)

def captured : Record := ⟨2,.object 3⟩

def firstEvents : List Event :=
  [⟨.get 0 .iterator,.ok (.object 1)⟩,
   ⟨.call .iterator 0 (.object 1) [],.ok (.object 2)⟩,
   ⟨.get 2 .next,.ok (.object 3)⟩]

def advanced : List Event :=
  [⟨.call (.method .next) 2 (.object 3) [.undef],.ok (.object 6)⟩,
   ⟨.get 6 .done,.ok (flag false)⟩]

theorem entered (f : Factory) (s : Counts) :
    Trace (host f) s (.method 0)
      ⟨.yield captured 6,if f.counted then s.bump .next else s,firstEvents ++ advanced⟩ ∧
    Trace (host f) s (resume captured ⟨.next,.undef⟩)
      ⟨.yield captured 6,if f.counted then s.bump .next else s,advanced⟩ := by
  constructor <;> apply transact_iff.mp <;> rfl

def absent (done : Response) : List Event :=
  [⟨.get 2 .raise,.ok .undef⟩,⟨.get 2 .leave,.ok (.object 4)⟩,
    ⟨.call .close 2 (.object 4) [],done⟩]

theorem missing (b d : Bool) (v : Option Text) (s : Counts) (x : V) :
    Trace (host ⟨b,false,.fields d v⟩) s (resume captured ⟨.raise,x⟩)
      ⟨.abrupt (.typeError .missingThrow),s.bump .leave,absent (.ok (.object 7))⟩ :=
  transact_iff.mp rfl

theorem malformed_cleanup (b : Bool) (n : Nat) (s : Counts) (x : V) :
    Trace (host ⟨b,false,.primitive n⟩) s (resume captured ⟨.raise,x⟩)
      ⟨.abrupt (.typeError .close),s.bump .leave,absent (.ok (.primitive (.number (.ofNat n))))⟩ :=
  transact_iff.mp rfl

theorem failing_cleanup (b : Bool) (why : Text) (s : Counts) (x : V) :
    Trace (host ⟨b,false,.raised why⟩) s (resume captured ⟨.raise,x⟩)
      ⟨.abrupt (.user (string why)),s.bump .leave,absent (.error (.user (string why)))⟩ :=
  transact_iff.mp rfl

theorem available (b : Bool) (cleanup : Release) (s : Counts) (x : V) :
    Trace (host ⟨b,true,cleanup⟩) s (resume captured ⟨.raise,x⟩)
      ⟨.abrupt (.user x),s.bump .raise,
       [⟨.get 2 .raise,.ok (.object 5)⟩,⟨.call (.method .raise) 2 (.object 5) [x],.error (.user x)⟩]⟩ :=
  transact_iff.mp rfl

def asked (x : V) (done : Response) :=
  [Event.mk (.get 2 .leave) (.ok (.object 4)),
    ⟨.call (.method .leave) 2 (.object 4) [x],done⟩]

theorem ret_false (b throws : Bool) (v : Option Text) (s : Counts) (x : V) :
    Trace (host ⟨b,throws,.fields false v⟩) s (resume captured ⟨.leave,x⟩)
      ⟨.yield captured 7,s.bump .leave,
       asked x (.ok (.object 7)) ++ [⟨.get 7 .done,.ok (flag false)⟩]⟩ :=
  transact_iff.mp rfl

theorem ret_true (b throws : Bool) (v : Option Text) (s : Counts) (x : V) :
    Trace (host ⟨b,throws,.fields true v⟩) s (resume captured ⟨.leave,x⟩)
      ⟨.returned (optional v),s.bump .leave,
       asked x (.ok (.object 7)) ++ [⟨.get 7 .done,.ok (flag true)⟩,⟨.get 7 .value,.ok (optional v)⟩]⟩ :=
  transact_iff.mp rfl

theorem ret_throw (b throws : Bool) (why : Text) (s : Counts) (x : V) :
    Trace (host ⟨b,throws,.raised why⟩) s (resume captured ⟨.leave,x⟩)
      ⟨.abrupt (.user (string why)),s.bump .leave,
       asked x (.error (.user (string why)))⟩ :=
  transact_iff.mp rfl

theorem ret_primitive (b throws : Bool) (n : Nat) (s : Counts) (x : V) :
    Trace (host ⟨b,throws,.primitive n⟩) s (resume captured ⟨.leave,x⟩)
      ⟨.abrupt (.typeError (.method .leave)),s.bump .leave,
       asked x (.ok (.primitive (.number (.ofNat n))))⟩ :=
  transact_iff.mp rfl

end JsProof.Test262.SmClose
