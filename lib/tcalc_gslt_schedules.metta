; Ordered images of one checked firing.
;
;   (schedule BOUNDARY (phase IMAGE (layout ("Rule" 0 1 1 3))) ...)
;
; Each image is an interpretation on the same pair of theories. A layout
; selects source premise positions in order, repeating a position to copy
; its proof. Omitted rules keep every position. Each phase checks its
; projected declaration and replays its selected source proof. The
; boundary determines the endpoints of every call, including children.
; Write (firing IMAGE LAYOUT) to check a local action on the selected
; contractions and equations, retaining all context permissions.
; An ordinary phase requires a map of the whole projected theory.
;
; After BOUNDARY an optional permissions section chooses declarations
; when an address is authorized in several ways. For example,
;
;   (permissions (route source (word (site 0 "Author") (site 1 "Reader")))
;                (route 0 (word (site 1 "Lead") (site 2 "Peer"))))
;
; Omit the word only when each opening has a unique permission.
; The resulting record cites the checked sites on both sides.
; An optional joins section follows any permissions. For example,
;
;   (joins (before 1 EQUALITY) (below 0 (joins (before finish PROOF))))
;
; The first equality leads into phase 1 at the root. The other finishes
; the path at premise 0. Phase numbers always refer to the full schedule.
; A proof uses the receiving scope at that call. Missing joins require
; equal endpoints up to binder renaming. No search chooses an equality.
;
; A single (quiet hidden) requires an address with no descendants.
; Use (quiet (site N "Rule") EQUALITY) to choose an equation at a
; root declaration. Neither supplies a missing phase or child.
;
; Use (under-call ADDRESS OPENING ORDER INPUT LOCAL-SCHEDULE) to
; execute the local schedule under the binders of each copy.
;
; gslt:transport-schedule-in returns (Scheduled ORIGINS PATH).
; gslt:check-schedule-in checks the supplied record against its source.
; Both use native replay for the input, the phases and the final path.
; The native view asks for membership. The rows view also compares the
; multiplicity of the selected tuple in finite relation tables.
;
; This fragment uses direct rule images, checked relation templates,
; uniquely determined contexts and one contraction per phase. It does
; not turn a pending image into a reachability search.
!(import! &self "tcalc_gslt_theory_maps.metta")
!(import! &self "gslt/interpretation/schedules.metta")
!(import! &self "gslt/interpretation/placements.metta")
!(import! &self "gslt/interpretation/scheduled_firings.metta")
