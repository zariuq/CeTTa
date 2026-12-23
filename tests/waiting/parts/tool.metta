; what a rule imports
!(bind! &tool (new-space))
!(add-atom &tool (saw))
!(add-atom &shed (hammer))
(= (use $tool) (used $tool))
