import Pilot

namespace Certificate273

theorem verified : direct ctx = true := by decide +kernel

theorem directCertificate : ∃ states, Checked ctx states := by
  have h := verified
  unfold direct at h
  split at h
  · cases h
  · exact ⟨_, check_sound h⟩

#print axioms verified
#print axioms directCertificate
end Certificate273
